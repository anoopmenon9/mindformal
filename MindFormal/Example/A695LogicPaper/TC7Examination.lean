import MindFormal.Example.A695LogicPaper.TC7NativeFields
import MindFormal.Run.A695LogicPaper.TC7OwnNoise
import MindFormal.Run.NativeHeldFocus

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.TC7
noncomputable section
open Set MeasureTheory MindFormal.OmissionTests
open scoped NNReal BigOperators

section Rates
variable {ν lam : ℚ} (hν : 0<ν) (hlam : 0<lam) (ε : ℝ) (hε : 0<ε)

theorem small_physical_regular :
    PhysicalCoefficientRegularity (smallInstance hν hlam ε hε 1).drift :=
  canonicalPresence_regular_of_primitives _
    (small_admission hν hlam ε hε (by norm_num : (0 : ℝ)<1)).regular
    (small_admission hν hlam ε hε (by norm_num : (0 : ℝ)<1)).presence_derivative_lipschitz

def examinationBound : ℝ := ‖(smallReference hν hlam ε hε 1 1).path‖

def examinationK : ℝ := fullBoxLipschitz (smallInstance hν hlam ε hε 1).drift
  (small_physical_regular hν hlam ε hε) 1 (examinationBound hν hlam ε hε+1)

def examinationError (noise : ℝ) : ℝ :=
  2000*noise*Real.exp (2*examinationK hν hlam ε hε)

/-- After both rates and all finite margins are fixed, one positive
loading pays both the global driver and examination corridor budgets. -/
theorem exists_small_noise {b δ : ℝ} (hb : 0<b) (hδ : 0<δ) :
    ∃ noise>0,1000*noise ≤ b ∧ examinationError hν hlam ε hε noise ≤ δ := by
  let A := 2000*Real.exp (2*examinationK hν hlam ε hε)
  have hA : 0<A := by positivity
  let noise := min (b/1000) (δ/A)/2
  have hn : 0<noise := half_pos (lt_min (div_pos hb (by norm_num)) (div_pos hδ hA))
  have hnb : noise ≤ b/1000 := by
    have h := min_le_left (b/1000) (δ/A)
    change min (b/1000) (δ/A)/2 ≤ b/1000
    linarith
  have hnδ : noise ≤ δ/A := by
    have h := min_le_right (b/1000) (δ/A)
    change min (b/1000) (δ/A)/2 ≤ δ/A
    linarith [div_pos hδ hA]
  refine ⟨noise,hn,by linarith,?_⟩
  have hmul := (le_div_iff₀ hA).mp hnδ
  unfold examinationError
  change 2000*noise*Real.exp (2*examinationK hν hlam ε hε) ≤ δ
  dsimp only [A] at hmul
  nlinarith

theorem small_reference_path (noise : ℝ) (H : ℝ≥0) (t : HorizonTime H) :
    (smallReference hν hlam ε hε noise H).path t=smallState t := by
  change tc7State (writeGain : ℝ) (↑(1/2 : ℚ)) tc7Levels examinationDrives
    retainedPerturbation t=smallState t
  simp only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
  rfl

theorem small_reference_start (noise : ℝ) (H : ℝ≥0) :
    (smallReference hν hlam ε hε noise H).start.val=smallState 0 := by
  change tc7State (writeGain : ℝ) (↑(1/2 : ℚ)) tc7Levels examinationDrives
    retainedPerturbation 0=smallState 0
  simp only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
  rfl

variable {Ω : Type*} [MeasurableSpace Ω] (noise : ℝ) (hn : 0<noise)
    (ground : EquationGround Ω Unit) (complete : CompletedEquationGround ground)
    (H : ℝ≥0) (u : ℝ → Fin 6 → ℝ) (hu : Measurable u) {U : ℝ}
    (hU : 0 ≤ U) (hub : ∀ t,‖u t‖ ≤ U) (hun : ∀ t,0 ≤ u t)
    (hzero : ∀ t∈Icc (0 : ℝ) 1,u t=0)
    (hbudget : examinationError hν hlam ε hε noise ≤ (1/1000 : ℝ))

local notation "E" => smallExperiment hν hlam ε hε noise hn ground complete H u hu hU hub hun
local notation "S" => AmplitudeData.toPhysicalNoiseData (NoiseExperiment.data
  (boundedOwnExperiment (E) hn (fun c z _ ↦ small_loading_row hν hlam ε hε noise c z)))
local notation "R" => smallReference hν hlam ε hε noise (1 : ℝ≥0)

def examinationControl : LearningHeldControl (S) (fun _ ↦ (R)) where
  U := 1
  B := examinationBound hν hlam ε hε
  C := 1
  d0 := 0
  dw := 1000*noise
  Δu := 0
  εu := 0
  hU := by norm_num
  hB := norm_nonneg _
  hC := by norm_num
  hd0 := le_rfl
  hdw := by positivity
  hΔu := le_rfl
  levels := fun _ ↦ 1000
  levels_pos := fun _ ↦ by norm_num
  rows := fun _ ↦ by change noise*1000 ≤ 1000*noise; exact (mul_comm _ _).le
  world := {ω | (S).Good ω}
  world_measurable := ((S).filtration.le 0) _ (physicalBrownian_good_measurable (S))
  world_mass := by
    have : IsProbabilityMeasure (S).μ := ground.probability
    change 1-0 ≤ (S).μ.real {ω | (S).Good ω}
    rw [measureReal_congr (ae_eq_univ.mpr (physicalBrownian_good_ae (S)))]
    simp
  reference_bound := fun _ t ↦ ContinuousMap.norm_coe_le_norm _ t
  reference_input := fun _ _ _ ↦ by change ‖(0 : Fin 6 → ℝ)‖ ≤ 1; simp
  start_bound := fun _ ↦ by
    rw [small_reference_start]
    change ‖smallState 0-smallState 0‖ ≤ 0
    simp
  input_bound := fun ω hω t ht ↦ by
    change ‖((E).supportHistory ω).input t‖ ≤ 1
    rw [small_experiment_input hν hlam ε hε noise hn ground complete H u hu
      hU hub hun ω hω t ht.1,hzero t ht]
    simp
  input_error := fun ω hω t ↦ by
    have he : (∫ s in (0 : ℝ)..(t : ℝ),
        ‖((S).globalData ω).input s-(R).input s‖)=∫ _s in (0 : ℝ)..(t : ℝ),(0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le t.property.1] at hs
      change ‖((E).supportHistory ω).input s-0‖=0
      rw [small_experiment_input hν hlam ε hε noise hn ground complete H u hu
        hU hub hun ω hω s hs.1,hzero s ⟨hs.1,hs.2.trans t.property.2⟩]
      simp
    rw [he]
    simp
  held := some 0
  mode := fun _ _ _ ↦ rfl
  closure := by
    change 2*(0+1000*noise+examinationK hν hlam ε hε*(0+0))*
      Real.exp (2*examinationK hν hlam ε hε*1)<1
    have he : 2*(0+1000*noise+examinationK hν hlam ε hε*(0+0))*
        Real.exp (2*examinationK hν hlam ε hε*1)=
        examinationError hν hlam ε hε noise := by simp only [mul_one]; unfold examinationError; ring
    rw [he]
    linarith
  margins := fun _ t ht y hy i ↦ by
    change ‖y.val-(R).path.IccExtend (1 : ℝ≥0).coe_nonneg t‖ ≤
      2*(0+1000*noise+examinationK hν hlam ε hε*(0+0))*
        Real.exp (2*examinationK hν hlam ε hε*1) at hy
    rw [ContinuousMap.coe_IccExtend,IccExtend_of_mem _ _ ht] at hy
    rw [small_reference_path] at hy
    have hcoord := norm_le_pi_norm (y.val-smallState t) (.inr (.inl i))
    rw [Real.norm_eq_abs] at hcoord
    have hx : |mindActivity y.val i-tc7Levels i| ≤ (1/1000 : ℝ) := by
      change |mindActivity y.val i-tc7Levels i| ≤ _ at hcoord
      have he : 2*(0+1000*noise+examinationK hν hlam ε hε*(0+0))*
          Real.exp (2*examinationK hν hlam ε hε*1)=
          examinationError hν hlam ε hε noise := by
        simp only [mul_one]
        unfold examinationError
        ring
      rw [he] at hy
      exact (hcoord.trans hy).trans hbudget
    change 0 ≤ min (mindActivity y.val i-(↑(21/200 : ℚ)))
      ((smallInstance hν hlam ε hε noise).reads.attention (physicalReadState i y)-
        (↑(11/100 : ℚ))) ↔ some (0 : Fin 6)=some i
    rw [(small_reads hν hlam ε hε noise (physicalReadState i y)).1]
    change 0 ≤ min (mindActivity y.val i-(↑(21/200 : ℚ)))
      (mindActivity y.val i-(↑(11/100 : ℚ))) ↔ some (0 : Fin 6)=some i
    norm_num only [Rat.cast_div,Rat.cast_ofNat] at *
    fin_cases i <;> norm_num [tc7Levels] at hx ⊢
    · constructor <;> linarith [(abs_le.mp hx).1]
    all_goals intro _; linarith [(abs_le.mp hx).2]

local notation "P" => examinationControl hν hlam ε hε noise hn ground complete
  H u hu hU hub hun hzero hbudget

theorem examination_control_error :
    (P).error=examinationError hν hlam ε hε noise := by
  change 2*(0+1000*noise+examinationK hν hlam ε hε*(0+0))*
    Real.exp (2*examinationK hν hlam ε hε*1)=examinationError hν hlam ε hε noise
  simp only [mul_one]
  unfold examinationError
  ring

theorem examination_control_failure : (P).failure ≤ (1/1000 : ℝ) := by
  apply (min_le_right _ _).trans
  change 0+ownFailure noise 1 (fun _ ↦ 1000) ≤ (1/1000 : ℝ)
  simpa only [zero_add] using own_failure_small hn (H:=1) (by norm_num)

include hzero hbudget in
/-- Native returns during the examination are proved on the complete
own run that will also supply the later response record. The world
prefix is a primitive zero input, not a supplied selection. -/
theorem native_examination_event :
    ∃ good : Set Ω,MeasurableSet good ∧ (999/1000 : ℝ) ≤ ground.μ.real good ∧
      good ⊆ {ω | (E).own.data.toPhysicalNoiseData.Good ω} ∧
      ∀ ω∈good,∀ t∈Icc (0 : ℝ) 1,
        ‖((E).supportHistory ω).state t-smallState t‖ ≤
          examinationError hν hlam ε hε noise ∧
        ((E).supportHistory ω).pulse t=heldMode (some 0) ∧
        ((E).supportHistory ω).input t=0 := by
  have : IsProbabilityMeasure (S).μ := ground.probability
  obtain ⟨good,hgm,hgs,hm,hp⟩ := physical_learning_held_event (S) (fun _ ↦ (R)) (P)
  have hfail := examination_control_failure hν hlam ε hε noise hn ground complete
    H u hu hU hub hun hzero hbudget
  change 1-(P).failure ≤ ground.μ.real good at hm
  refine ⟨good,hgm,by linarith, hgs,?_⟩
  intro ω hω t ht
  have h := hp ω hω t ht
  rw [examination_control_error] at h
  have hc := h.1
  change ‖((E).supportHistory ω).state t-(R).path.IccExtend
    (1 : ℝ≥0).coe_nonneg t‖ ≤ examinationError hν hlam ε hε noise at hc
  change t∈Icc (0 : ℝ) ((1 : ℝ≥0) : ℝ) at ht
  rw [ContinuousMap.coe_IccExtend,IccExtend_of_mem _ _ ht,small_reference_path] at hc
  refine ⟨hc,h.2,?_⟩
  rw [small_experiment_input hν hlam ε hε noise hn ground complete H u hu
    hU hub hun ω (hgs hω) t ht.1,hzero t ht]

end Rates
end
end MindFormal.A695LogicPaper.TC7
