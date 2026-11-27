import MindFormal.Example.OmissionTests.TC7Mind
import MindFormal.Run.ChapterBundles

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! The positive-noise native examination of TC7. This module proves an
examination event, not the later stop/continue answer reversal. -/
namespace MindFormal.OmissionTests
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal Topology

/-- The right and wrong finite gains of the complete reference at time one. -/
def tc7Gain (i : Fin 6) : ℝ :=
  mindRelation (tc7State (n := 1) (T := Unit) 1 (1/2)
    tc7Levels tc7Drives tc7Perturbation 1) i 2-
    mindRelation (tc7State (n := 1) (T := Unit) 1 (1/2)
      tc7Levels tc7Drives tc7Perturbation 0) i 2

/-- The error is chosen after both strict gains, also below the native
focus margins. None of these margins is a supplied hypothesis. -/
def tc7Tolerance : ℝ := min (1/1000) (min (tc7Gain 1/4) ((tc7Gain 0-tc7Gain 1)/8))

theorem tc7Tolerance_bounds :
    0 < tc7Tolerance ∧ tc7Tolerance ≤ 1/1000 ∧
      4*tc7Tolerance ≤ tc7Gain 1 ∧ 8*tc7Tolerance ≤ tc7Gain 0-tc7Gain 1 := by
  have hg : 0 < tc7Gain 1 ∧ tc7Gain 1 < tc7Gain 0 := tc7_reference_gains (by norm_num)
  have h1 := min_le_left (tc7Gain 1/4) ((tc7Gain 0-tc7Gain 1)/8)
  have h2 := min_le_right (tc7Gain 1/4) ((tc7Gain 0-tc7Gain 1)/8)
  have h3 := min_le_right (1/1000:ℝ) (min (tc7Gain 1/4) ((tc7Gain 0-tc7Gain 1)/8))
  refine ⟨?_,min_le_left _ _,?_,?_⟩
  · exact lt_min (by norm_num) (lt_min (by linarith) (by linarith))
  · change 4*min _ _ ≤ _
    linarith
  · change 8*min _ _ ≤ _
    linarith

section Rates
variable {ν lam : ℚ} (hν : 0 < ν) (hlam : 0 < lam) (ε : ℝ) (hε : 0 < ε)

/-- The proved physical regularity is the admission's canonical one. -/
theorem tc7_physical_regular : PhysicalCoefficientRegularity (tc7Instance hν hlam ε hε 1).drift :=
  canonicalPresence_regular_of_primitives _
    (tc7_admission hν hlam ε hε (by norm_num : (0:ℝ)<1)).regular
    (tc7_admission hν hlam ε hε (by norm_num : (0:ℝ)<1)).presence_derivative_lipschitz

def tc7ReferenceBound : ℝ := ‖(tc7MindReference hν hlam ε hε 1 1).path‖

def tc7K : ℝ := fullBoxLipschitz (tc7Instance hν hlam ε hε 1).drift
  (tc7_physical_regular hν hlam ε hε) 1 (tc7ReferenceBound hν hlam ε hε+1)

/-- The strictly positive loading is chosen last, from the proved compact
Lipschitz constant and the already fixed reference/native margins. -/
def tc7Noise : ℝ := tc7Tolerance/(20*Real.exp (2*tc7K hν hlam ε hε))

theorem tc7Noise_budget : 0 < tc7Noise hν hlam ε hε ∧
    learningCorridorError (tc7Instance hν hlam ε hε 1).drift
      (tc7_physical_regular hν hlam ε hε) 1 1 (tc7ReferenceBound hν hlam ε hε) 1
      0 (10*tc7Noise hν hlam ε hε) 0 0 = tc7Tolerance := by
  constructor
  · exact div_pos tc7Tolerance_bounds.1 (by positivity)
  · unfold learningCorridorError
    change 2*(0+10*tc7Noise hν hlam ε hε+tc7K hν hlam ε hε*(0+0))*
      Real.exp (2*tc7K hν hlam ε hε*1) = tc7Tolerance
    simp only [tc7Noise]
    field_simp
    ring

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The examination world supplies zero input on every history. -/
def tc7World (G : EquationGround Ω Unit) :
    ConstructedWorld (tc7Instance hν hlam ε hε (tc7Noise hν hlam ε hε)) G where
  world := fun _ _ _ ↦ 0
  causal := {
    joint := measurable_const
    history_progressive := fun _ ↦ measurable_const
    common_bound := Filter.Eventually.of_forall (fun _ _ _ _ _ ↦
      ⟨1,by norm_num,fun _ _ ↦ by change ‖(0:Fin 6→ℝ)‖ ≤ 1; simp⟩) }
  nonnegative := fun _ _ _ _ _ ↦ le_rfl
  off_sensed := fun _ _ _ _ _ _ _ ↦ rfl

/-- The actual constant-noise experiment uses the existing adapter. -/
def tc7Experiment (G : EquationGround Ω Unit) (hG : CompletedEquationGround G) :
    AdmittedExperiment Ω 6 1 Unit Unit Unit where
  mind := tc7Instance hν hlam ε hε (tc7Noise hν hlam ε hε)
  admission := tc7_admission hν hlam ε hε (tc7Noise_budget hν hlam ε hε).1
  constant := ⟨fun c _ ↦ tc7Noise hν hlam ε hε *
    (match c with | .inr (.inr (.inr _)) => 0 | _ => 1),fun _ ↦ by
      ext c j
      rcases c with c | (c | (c | c)) <;>
        simp [tc7Instance,tc7Data,omissionData,RationalMind.toInstance]⟩
  ground := G
  completed := hG
  world := tc7World hν hlam ε hε G
  start := ⟨fun _ ↦ (tc7MindReference hν hlam ε hε 1 1).start,measurable_const⟩

theorem tc7_actual_input (G : EquationGround Ω Unit) (hG : CompletedEquationGround G)
    (z : Ω) (hz : (tc7Experiment hν hlam ε hε G hG).data.toPhysicalBrownianData.Good z)
    (t : ℝ) (ht : 0 ≤ t) :
    ((tc7Experiment hν hlam ε hε G hG).data.toPhysicalBrownianData.globalData z).input t = 0 := by
  simp only [PhysicalGlobalData.input,PhysicalNoiseData.globalData,hz,ite_true,max_eq_left ht]
  rfl

/-- Every field of the native held-focus control is constructed. The
induction in physical_learning_held_event derives the wrong thought's returns. -/
def tc7Control (G : EquationGround Ω Unit) (hG : CompletedEquationGround G) :
    LearningHeldControl (tc7Experiment hν hlam ε hε G hG).data.toPhysicalBrownianData
      (fun _ ↦ tc7MindReference hν hlam ε hε 1 1) where
  U := 1
  B := tc7ReferenceBound hν hlam ε hε
  C := 1
  d0 := 0
  dw := 10*tc7Noise hν hlam ε hε
  Δu := 0
  εu := 0
  hU := by norm_num
  hB := norm_nonneg _
  hC := by norm_num
  hd0 := le_rfl
  hdw := by positivity [(tc7Noise_budget hν hlam ε hε).1]
  hΔu := le_rfl
  levels := fun _ ↦ 10
  levels_pos := fun _ ↦ by norm_num
  rows := fun c ↦ by
    change (∑ _ : Unit, |tc7Noise hν hlam ε hε *
      (match c with | .inr (.inr (.inr _)) => 0 | _ => 1)| *10) ≤ _
    rcases c with c | (c | (c | c)) <;>
      simp [abs_of_pos (tc7Noise_budget hν hlam ε hε).1,
        (tc7Noise_budget hν hlam ε hε).1.le,mul_comm]
  world := {z | (tc7Experiment hν hlam ε hε G hG).data.toPhysicalBrownianData.Good z}
  world_measurable := ((tc7Experiment hν hlam ε hε G hG).data.toPhysicalBrownianData.filtration.le 0)
    _ (physicalBrownian_good_measurable _)
  world_mass := by
    let S := (tc7Experiment hν hlam ε hε G hG).data.toPhysicalBrownianData
    have : IsProbabilityMeasure S.μ := G.probability
    change 1-0 ≤ S.μ.real {z | S.Good z}
    rw [measureReal_congr (ae_eq_univ.mpr (physicalBrownian_good_ae S))]
    simp
  reference_bound := fun _ t ↦ ContinuousMap.norm_coe_le_norm _ t
  reference_input := fun _ _ _ ↦ by change ‖(0:Fin 6→ℝ)‖ ≤ 1; simp
  start_bound := fun _ ↦ by
    change ‖(tc7MindReference hν hlam ε hε 1 1).start.val-
      (tc7MindReference hν hlam ε hε 1 1).start.val‖ ≤ 0
    simp
  input_bound := fun z hz t ht ↦ by rw [tc7_actual_input hν hlam ε hε G hG z hz t ht.1]; simp
  input_error := fun z hz t ↦ by
    have he : (∫ s in (0:ℝ)..t,
        ‖((tc7Experiment hν hlam ε hε G hG).data.toPhysicalBrownianData.globalData z).input s-
          (tc7MindReference hν hlam ε hε 1 1).input s‖) = ∫ _s in (0:ℝ)..t, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le t.property.1] at hs
      dsimp only
      rw [tc7_actual_input hν hlam ε hε G hG z hz s hs.1]
      change ‖(0:Fin 6→ℝ)-0‖ = 0
      simp
    rw [he]
    simp
  held := some 0
  mode := fun _ _ _ ↦ rfl
  closure := by
    change learningCorridorError (tc7Instance hν hlam ε hε 1).drift
      (tc7_physical_regular hν hlam ε hε) 1 1 (tc7ReferenceBound hν hlam ε hε) 1
      0 (10*tc7Noise hν hlam ε hε) 0 0 < 1
    rw [(tc7Noise_budget hν hlam ε hε).2]
    linarith [tc7Tolerance_bounds.2.1]
  margins := fun _ t ht y hy i ↦ by
    change ‖y.val-(tc7MindReference hν hlam ε hε 1 1).path.IccExtend (1:ℝ≥0).coe_nonneg t‖ ≤
      learningCorridorError (tc7Instance hν hlam ε hε 1).drift
        (tc7_physical_regular hν hlam ε hε) 1 1 (tc7ReferenceBound hν hlam ε hε) 1
        0 (10*tc7Noise hν hlam ε hε) 0 0 at hy
    rw [(tc7Noise_budget hν hlam ε hε).2] at hy
    rw [ContinuousMap.coe_IccExtend, IccExtend_of_mem _ _ ht,tc7MindReference_path] at hy
    have hc := norm_le_pi_norm (y.val-
      tc7State (n := 1) (T := Unit) 1 (1/2) tc7Levels tc7Drives tc7Perturbation t)
      (.inr (.inl i))
    have hx : |mindActivity y.val i-tc7Levels i| ≤ 1/1000 := by
      simpa only [Pi.sub_apply,Real.norm_eq_abs,mindActivity,tc7State,Sum.elim_inr,Sum.elim_inl] using
        (hc.trans hy).trans tc7Tolerance_bounds.2.1
    change 0 ≤ min (mindActivity y.val i-(↑(21/200:ℚ)))
      ((tc7Instance hν hlam ε hε (tc7Noise hν hlam ε hε)).reads.attention (physicalReadState i y)-(↑(11/100:ℚ))) ↔
        some (0:Fin 6) = some i
    rw [(tc7_reads hν hlam ε hε (tc7Noise hν hlam ε hε) (physicalReadState i y)).1]
    change 0 ≤ min (mindActivity y.val i-(↑(21/200:ℚ)))
      (mindActivity y.val i-(↑(11/100:ℚ))) ↔ some (0:Fin 6) = some i
    norm_num only [Rat.cast_div,Rat.cast_ofNat] at *
    fin_cases i <;> norm_num [tc7Levels] at hx ⊢
    · constructor <;> linarith [(abs_le.mp hx).1]
    all_goals intro _; linarith [(abs_le.mp hx).2]

/-- The computed native control error is the preselected strict tolerance. -/
theorem tc7Control_error (G : EquationGround Ω Unit) (hG : CompletedEquationGround G) :
    (tc7Control hν hlam ε hε G hG).error = tc7Tolerance :=
  (tc7Noise_budget hν hlam ε hε).2

/-- One Brownian source, horizon one and level ten give the explicit
failure price 2/51. Every required row loads that source positively. -/
theorem tc7Control_failure (G : EquationGround Ω Unit) (hG : CompletedEquationGround G) :
    (tc7Control hν hlam ε hε G hG).failure ≤ 2/51 := by
  apply (min_le_right _ _).trans
  change 0+sourceExcursionFailure 1 (fun _ : Unit ↦ 10) ≤ 2/51
  have he : (51:ℝ) ≤ Real.exp 50 := by linarith [Real.add_one_le_exp (50:ℝ)]
  have hx : Real.exp (-50) ≤ 1/51 := by
    rw [Real.exp_neg,←one_div]
    exact one_div_le_one_div_of_le (by norm_num) he
  norm_num [sourceExcursionFailure]
  linarith

/-- Native examination of an admitted TC7 mind, with positive required
noise, both writers and the moving value bank. On a positive-mass measurable
event the wrong thought receives native returns, both cue links strengthen,
and the wrong increment strictly exceeds the correct increment. -/
theorem tc7_examination_event (G : EquationGround Ω Unit) (hG : CompletedEquationGround G) :
    let A := tc7Experiment hν hlam ε hε G hG
    let S := A.data.toPhysicalBrownianData
    ∃ good : Set Ω, MeasurableSet good ∧ (49/51:ℝ) ≤ G.μ.real good ∧
      ∀ z ∈ good,
        (∀ t ∈ Icc (0:ℝ) 1,
          ‖(S.globalData z).state t-tc7State 1 (1/2) tc7Levels tc7Drives tc7Perturbation t‖ ≤
            tc7Tolerance ∧ (S.globalData z).pulse t = heldMode (some 0) ∧
            (S.globalData z).input t = 0) ∧
        (0 < (S.globalData z).W 1 1 2-(S.globalData z).W 0 1 2) ∧
        (S.globalData z).W 1 1 2-(S.globalData z).W 0 1 2 <
          (S.globalData z).W 1 0 2-(S.globalData z).W 0 0 2 := by
  intro A S
  have : IsProbabilityMeasure S.μ := G.probability
  obtain ⟨good,hgm,hgs,hm,hp⟩ := physical_learning_held_event S
    (fun _ ↦ tc7MindReference hν hlam ε hε 1 1) (tc7Control hν hlam ε hε G hG)
  have hb (z : Ω) (hz : z ∈ good) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      ‖(S.globalData z).state t-tc7State 1 (1/2) tc7Levels tc7Drives tc7Perturbation t‖ ≤
        tc7Tolerance := by
    change t ∈ Icc 0 ((1:ℝ≥0):ℝ) at ht
    have h := (hp z hz t ht).1
    rw [tc7Control_error] at h
    change ‖(S.globalData z).state t-
      (tc7MindReference hν hlam ε hε 1 1).path.IccExtend (1:ℝ≥0).coe_nonneg t‖ ≤ _ at h
    rw [ContinuousMap.coe_IccExtend,IccExtend_of_mem _ _ ht,tc7MindReference_path] at h
    exact h
  refine ⟨good,hgm,?_,?_⟩
  · change 1-(tc7Control hν hlam ε hε G hG).failure ≤ G.μ.real good at hm
    linarith [tc7Control_failure hν hlam ε hε G hG]
  · intro z hz
    have hzero : (S.globalData z).state 0 =
        tc7State 1 (1/2) tc7Levels tc7Drives tc7Perturbation 0 := by
      rw [physicalGlobal_state_zero]
      change (tc7MindReference hν hlam ε hε 1 1).start.val = _
      rw [←learningReference_initial]
      exact tc7MindReference_path hν hlam ε hε 1 1 _
    have hc (i : Fin 6) :
        |((S.globalData z).W 1 i 2-(S.globalData z).W 0 i 2)-tc7Gain i| ≤ tc7Tolerance := by
      have hc := norm_le_pi_norm ((S.globalData z).state 1-
        tc7State (n := 1) (T := Unit) 1 (1/2) tc7Levels tc7Drives tc7Perturbation 1) (.inl (i,2))
      have he := hc.trans (hb z hz 1 (by norm_num))
      rw [Real.norm_eq_abs] at he
      change |mindRelation ((S.globalData z).state 1) i 2-
        mindRelation (tc7State 1 (1/2) tc7Levels tc7Drives tc7Perturbation 1) i 2| ≤ _ at he
      change |(mindRelation ((S.globalData z).state 1) i 2-
        mindRelation ((S.globalData z).state 0) i 2)-tc7Gain i| ≤ _
      rw [hzero]
      unfold tc7Gain
      simpa only [sub_sub_sub_cancel_right] using he
    refine ⟨fun t ht ↦ ⟨hb z hz t ht,(hp z hz t ht).2,
      tc7_actual_input hν hlam ε hε G hG z (hgs hz) t ht.1⟩,?_,?_⟩
    · linarith [(abs_le.mp (hc 1)).1,tc7Tolerance_bounds.1,tc7Tolerance_bounds.2.2.1]
    · linarith [(abs_le.mp (hc 1)).2,(abs_le.mp (hc 0)).1,
        tc7Tolerance_bounds.1,tc7Tolerance_bounds.2.2.2]

/-- Every required coordinate has strictly positive loading at every
argument of this existential constant-noise member. Trace innovations are zero. -/
theorem tc7_required_noise (G : EquationGround Ω Unit) (hG : CompletedEquationGround G)
    (z : InstanceArguments 6 1 Unit Unit) :
    let I := (tc7Experiment hν hlam ε hε G hG).mind
    (∀ i j, 0 < I.amplitude z (.inl (i,j)) ()) ∧
    (∀ i, 0 < I.amplitude z (.inr (.inl i)) ()) ∧
    (∀ i, 0 < I.amplitude z (.inr (.inr (.inl (i,0,())))) ()) ∧
    (∀ i, I.amplitude z (.inr (.inr (.inr (i,())))) () = 0) := by
  simp [tc7Experiment,tc7Instance,tc7Data,omissionData,RationalMind.toInstance,
    (tc7Noise_budget hν hlam ε hε).1]


end Rates
end
end MindFormal.OmissionTests
