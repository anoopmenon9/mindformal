import MindFormal.Example.A617Transaction.SourceFamily
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.A617Transaction.Source
noncomputable section
open Set MeasureTheory OmissionTests
open scoped BigOperators NNReal

variable {ν lam : ℚ} (hν : 0 < ν) (hlam : 0 < lam) (ε : ℝ) (hε : 0 < ε)

theorem regular : PhysicalCoefficientRegularity (mind hν hlam ε hε 1).drift :=
  canonicalPresence_regular_of_primitives _
    (admission hν hlam ε hε (by norm_num : (0:ℝ)<1)).regular
    (admission hν hlam ε hε (by norm_num : (0:ℝ)<1)).presence_derivative_lipschitz
def pathBound (D : ℝ) (H : ℝ≥0) : ℝ := ‖(reference hν hlam ε hε D 1 H).path‖
def corridorK (D : ℝ) (H : ℝ≥0) : ℝ :=
  fullBoxLipschitz (mind hν hlam ε hε 1).drift (regular hν hlam ε hε)
    1 (pathBound hν hlam ε hε D H+1)
def tolerance (δ : ℝ) : ℝ := min δ (1/1000)
def biasRadius (D δ : ℝ) (H : ℝ≥0) : ℝ :=
  tolerance δ/(8*Real.exp (2*corridorK hν hlam ε hε D H*H))
def noise (D δ L : ℝ) (H : ℝ≥0) : ℝ := biasRadius hν hlam ε hε D δ H/L

theorem biasRadius_pos (D : ℝ) {δ : ℝ} (hδ : 0 < δ) (H : ℝ≥0) :
    0 < biasRadius hν hlam ε hε D δ H := by
  apply div_pos _ (by positivity)
  exact lt_min hδ (by norm_num)

theorem noise_pos (D : ℝ) {δ L : ℝ} (hδ : 0 < δ) (hL : 0 < L) (H : ℝ≥0) :
    0 < noise hν hlam ε hε D δ L H :=
  div_pos (biasRadius_pos hν hlam ε hε D hδ H) hL

theorem corridor_error (D δ : ℝ) (H : ℝ≥0) :
    learningCorridorError (mind hν hlam ε hε 1).drift (regular hν hlam ε hε)
      H 1 (pathBound hν hlam ε hε D H) 1
      (biasRadius hν hlam ε hε D δ H) (biasRadius hν hlam ε hε D δ H) 0 0=tolerance δ/2 := by
  unfold learningCorridorError
  change 2*(biasRadius hν hlam ε hε D δ H+biasRadius hν hlam ε hε D δ H+
    corridorK hν hlam ε hε D H*(0+0))*Real.exp (2*corridorK hν hlam ε hε D H*H)=_
  unfold biasRadius
  field_simp
  ring

theorem reference_focus_margin (D δ : ℝ) (hδ : 0 < δ) (t : ℝ)
    (y : PhysicalState 6 1 Unit Unit) (hy : ‖y.val-referenceState D t‖ ≤ tolerance δ/2)
    (z : ℝ) (i : Fin 6) :
    0 ≤ (mind hν hlam ε hε z).reads.guards true y i ↔ some (0:Fin 6)=some i := by
  have hc := norm_le_pi_norm (y.val-referenceState D t) (.inr (.inl i))
  have hx : |mindActivity y.val i-tc7Levels i| ≤ 1/1000 := by
    have ht : tolerance δ/2 ≤ 1/1000 := by
      have hh := min_le_right δ (1/1000:ℝ)
      have hp : 0 < tolerance δ := lt_min hδ (by norm_num)
      dsimp only [tolerance] at *
      linarith
    exact (show |mindActivity y.val i-tc7Levels i| ≤ tolerance δ/2 by
      simpa only [Pi.sub_apply,Real.norm_eq_abs,mindActivity,referenceState,tc7State,
        Sum.elim_inr,Sum.elim_inl] using hc.trans hy).trans ht
  change 0 ≤ min (mindActivity y.val i-(↑(21/200:ℚ)))
    ((mind hν hlam ε hε z).reads.attention (physicalReadState i y)-(↑(11/100:ℚ))) ↔ _
  change 0 ≤ min (mindActivity y.val i-(↑(21/200:ℚ)))
    ((tc7Instance hν hlam ε hε z).reads.attention (physicalReadState i y)-(↑(11/100:ℚ))) ↔ _
  rw [(tc7_reads hν hlam ε hε z (physicalReadState i y)).1]
  change 0 ≤ min (mindActivity y.val i-(↑(21/200:ℚ)))
    (mindActivity y.val i-(↑(11/100:ℚ))) ↔ _
  norm_num only [Rat.cast_div,Rat.cast_ofNat] at *
  fin_cases i <;> norm_num [tc7Levels] at hx ⊢
  · constructor <;> linarith [(abs_le.mp hx).1]
  all_goals intro _; linarith [(abs_le.mp hx).2]

variable {Ω : Type*} [MeasurableSpace Ω]
  (D ρ : ℝ) (hρ : 0 < ρ) {δ L : ℝ} (hδ : 0 < δ) (hL : 0 < L) (H : ℝ≥0)
  (f : ℝ × FiniteActionHistory (Fin 6) → Fin 6 → ℝ) (hf : Measurable f)
  (U : ℝ) (hU : 0 ≤ U) (hfb : ∀ h i,0 ≤ f h i ∧ f h i ≤ U)
  (G : EquationGround Ω Unit) (hG : CompletedEquationGround G)
  (θ : Ω → ℝ) (hθ : Measurable[G.filtration 0] θ)

def nativeExperiment := experiment hν hlam ε hε D ρ hρ H f hf U hU hfb G hG θ hθ

theorem acquisition_input (ω : Ω)
    (hω : (nativeExperiment hν hlam ε hε D ρ hρ H f hf U hU hfb G hG θ hθ).data.toPhysicalBrownianData.Good ω)
    (t : ℝ) (ht : t ∈ Icc 0 (H:ℝ)) :
    (((nativeExperiment hν hlam ε hε D ρ hρ H f hf U hU hfb G hG θ hθ).data.toPhysicalBrownianData).globalData ω).input t=0 := by
  simp only [PhysicalGlobalData.input,PhysicalNoiseData.globalData,hω,ite_true,max_eq_left ht.1]
  change queryInput H f (t,_) = 0
  exact ite_eq_left ht.2

def control (hsmall : ρ ≤ noise hν hlam ε hε D δ L H) (hθb : ∀ ω,|θ ω| ≤ biasRadius hν hlam ε hε D δ H) :
    LearningHeldControl
      (nativeExperiment hν hlam ε hε D ρ hρ H f hf U hU hfb G hG θ hθ).data.toPhysicalBrownianData
      (fun _ ↦ reference hν hlam ε hε D 1 H) where
  U := 1
  B := pathBound hν hlam ε hε D H
  C := 1
  d0 := biasRadius hν hlam ε hε D δ H
  dw := biasRadius hν hlam ε hε D δ H
  Δu := 0
  εu := 0
  hU := by norm_num
  hB := norm_nonneg _
  hC := by norm_num
  hd0 := (biasRadius_pos hν hlam ε hε D hδ H).le
  hdw := (biasRadius_pos hν hlam ε hε D hδ H).le
  hΔu := le_rfl
  levels := fun _ ↦ L
  levels_pos := fun _ ↦ hL
  rows := fun c ↦ by
    change (∑ _ : Unit,|ρ*
      (match c with | .inr (.inr (.inr _)) => 0 | _ => 1)| * L) ≤ _
    have he : ρ*L ≤ biasRadius hν hlam ε hε D δ H := (le_div_iff₀ hL).mp hsmall
    rcases c with c | (c | (c | c)) <;>
      simp [abs_of_pos hρ,he,(biasRadius_pos hν hlam ε hε D hδ H).le]
  world := {ω | (nativeExperiment hν hlam ε hε D ρ hρ H f hf U hU hfb G hG θ hθ).data.toPhysicalBrownianData.Good ω}
  world_measurable := by
    exact G.filtration.le 0 _ (physicalBrownian_good_measurable _)
  world_mass := by
    let S := (nativeExperiment hν hlam ε hε D ρ hρ H f hf U hU hfb G hG θ hθ).data.toPhysicalBrownianData
    have : IsProbabilityMeasure S.μ := G.probability
    change 1-0 ≤ S.μ.real {ω | S.Good ω}
    rw [measureReal_congr (ae_eq_univ.mpr (physicalBrownian_good_ae S))]
    simp
  reference_bound := fun _ t ↦ ContinuousMap.norm_coe_le_norm _ t
  reference_input := fun _ _ _ ↦ by change ‖(0:Fin 6→ℝ)‖ ≤ 1; simp
  start_bound := fun ω ↦ by
    change ‖(initial D (θ ω)).val-(reference hν hlam ε hε D 1 H).start.val‖ ≤ _
    rw [←learningReference_initial,reference_path]
    exact (initial_distance D (θ ω)).trans (hθb ω)
  input_bound := fun ω hω t ht ↦ by
    rw [acquisition_input hν hlam ε hε D ρ hρ H f hf U hU hfb G hG θ hθ ω hω t ht]
    simp
  input_error := fun ω hω t ↦ by
    have he : (∫ s in (0:ℝ)..t,
        ‖(((nativeExperiment hν hlam ε hε D ρ hρ H f hf U hU hfb G hG θ hθ).data.toPhysicalBrownianData).globalData ω).input s-
          (reference hν hlam ε hε D 1 H).input s‖)=∫ _s in (0:ℝ)..t,(0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le t.property.1] at hs
      dsimp only
      rw [acquisition_input hν hlam ε hε D ρ hρ H f hf U hU hfb G hG θ hθ ω hω s
        ⟨hs.1,hs.2.trans t.property.2⟩]
      change ‖(0:Fin 6→ℝ)-0‖=0
      simp
    rw [he,intervalIntegral.integral_zero]
  held := some 0
  mode := fun _ _ _ ↦ rfl
  closure := by
    change learningCorridorError (mind hν hlam ε hε 1).drift (regular hν hlam ε hε)
      H 1 (pathBound hν hlam ε hε D H) 1
      (biasRadius hν hlam ε hε D δ H) (biasRadius hν hlam ε hε D δ H) 0 0 < 1
    rw [corridor_error]
    have := min_le_right δ (1/1000:ℝ)
    dsimp only [tolerance]
    linarith
  margins := fun _ t ht y hy i ↦ by
    change ‖y.val-(reference hν hlam ε hε D 1 H).path.IccExtend H.coe_nonneg t‖ ≤
      learningCorridorError (mind hν hlam ε hε 1).drift (regular hν hlam ε hε)
        H 1 (pathBound hν hlam ε hε D H) 1
        (biasRadius hν hlam ε hε D δ H) (biasRadius hν hlam ε hε D δ H) 0 0 at hy
    rw [corridor_error,ContinuousMap.coe_IccExtend,IccExtend_of_mem _ _ ht,reference_path] at hy
    change 0 ≤ (mind hν hlam ε hε ρ).reads.guards true y i ↔ _
    exact reference_focus_margin hν hlam ε hε D δ hδ t y hy ρ i

include hδ hL in
/-- An arbitrarily small finite full-state perturbation of S11, with a
uniform ordinary initial-bias radius and every required innovation strictly
positive. IV's held mode is derived at every release. V and its returned
history keep running; the subsequent query callback is part of this same
experiment and changes no acquisition coefficient retrospectively. -/
theorem active_acquisition (hsmall : ρ ≤ noise hν hlam ε hε D δ L H) (hθb : ∀ ω,|θ ω| ≤ biasRadius hν hlam ε hε D δ H) :
    let E := nativeExperiment hν hlam ε hε D ρ hρ H f hf U hU hfb G hG θ hθ
    let S := E.data.toPhysicalBrownianData
    ∃ good : Set Ω,MeasurableSet good ∧ good ⊆ {ω | S.Good ω} ∧
      1-min 1 (sourceExcursionFailure H (fun _ : Unit ↦ L)) ≤ G.μ.real good ∧
      ∀ ω ∈ good,∀ t ∈ Icc 0 (H:ℝ),
        ‖(S.globalData ω).state t-referenceState D t‖ < δ ∧
        (S.globalData ω).pulse t=heldMode (some 0) ∧ (S.globalData ω).input t=0 := by
  intro E S
  have : IsProbabilityMeasure S.μ := G.probability
  let C := control hν hlam ε hε D ρ hρ hδ hL H f hf U hU hfb G hG θ hθ hsmall hθb
  obtain ⟨good,hgm,hgs,hm,hp⟩ := physical_learning_held_event S
    (fun _ ↦ reference hν hlam ε hε D 1 H) C
  refine ⟨good,hgm,hgs,?_,?_⟩
  · change 1-min 1 (0+sourceExcursionFailure H (fun _ : Unit ↦ L)) ≤ G.μ.real good at hm
    simpa only [zero_add] using hm
  · intro ω hω t ht
    have hh := (hp ω hω t ht).1
    change ‖(S.globalData ω).state t-(reference hν hlam ε hε D 1 H).path.IccExtend H.coe_nonneg t‖ ≤
      learningCorridorError (mind hν hlam ε hε 1).drift (regular hν hlam ε hε)
        H 1 (pathBound hν hlam ε hε D H) 1
        (biasRadius hν hlam ε hε D δ H) (biasRadius hν hlam ε hε D δ H) 0 0 at hh
    rw [corridor_error,ContinuousMap.coe_IccExtend,IccExtend_of_mem _ _ ht,reference_path] at hh
    have htδ : tolerance δ/2 < δ := by
      have hp : 0 < tolerance δ := lt_min hδ (by norm_num)
      have he := min_le_left δ (1/1000:ℝ)
      dsimp only [tolerance] at *
      linarith
    exact ⟨hh.trans_lt htδ,(hp ω hω t ht).2,
      acquisition_input hν hlam ε hε D ρ hρ H f hf U hU hfb G hG θ hθ ω (hgs hω) t ht⟩

end
end MindFormal.A617Transaction.Source
