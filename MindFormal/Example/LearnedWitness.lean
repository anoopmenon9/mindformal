import MindFormal.Example.LearnedReference
import MindFormal.Run.LearningBrownianEvent
set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal Topology BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

/-- 02.20: the full assembled drift's computed compact-box Lipschitz
constant at input radius one and state radius two; no bound is an input. -/
def learnedK : ℝ := fullBoxLipschitz learnedDrift learned_physical_regular 1 2

/-- 02.20: the positive constant noise loading is computed from the
full drift constant, so ten-unit source excursions give error exactly 1/50. -/
def learnedNoise : ℝ := 1 / (1000 * Real.exp (2*learnedK))

/-- 02.20: the computed loading is strictly positive; the complete
unit-horizon corridor expression is exactly 1/50, below clearance one. -/
theorem learned_noise_budget : 0 < learnedNoise ∧
    learningCorridorError learnedDrift learned_physical_regular 1 1 1 1
      0 (10*learnedNoise) 0 0 = 1/50 := by
  constructor
  · unfold learnedNoise; positivity
  · simp only [learningCorridorError, add_zero, mul_zero, zero_add, mul_one]
    norm_num only [show (1 : ℝ)+1 = 2 by norm_num]
    change 2*(10*learnedNoise)*Real.exp (2*learnedK) = 1/50
    unfold learnedNoise
    field_simp
    ring

/-- 02.20: norm bound one for the predetermined teaching input at
every nonnegative time; it follows from the computed scalar interval bounds. -/
theorem learned_input_bound (t : ℝ) (ht : 0 ≤ t) : ‖learnedInput t‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).mpr
  intro i
  rw [Real.norm_eq_abs, abs_of_nonneg (learned_input_nonnegative t i)]
  exact (learned_bounds t ht).2.2.1 i |>.2

/-- 02.12: the explicit input is a measurable function of real time;
no dependence on realized states, noise or native records enters its definition. -/
theorem learned_input_measurable : Measurable learnedInput := by
  unfold learnedInput learnedLink
  fun_prop

variable {Ω : Type*} [MeasurableSpace Ω]

/-- 02.12: the teaching world ignores actions and delivers learnedInput.
Its progressiveness and one common bound before all histories and horizons
are proved from measurability in time and the explicit input bound. -/
def learnedWorld (G : EquationGround Ω (Fin 3)) :
    ConstructedWorld (learnedInstance learnedNoise) G where
  world := fun t _ _ ↦ learnedInput t
  causal := {
    joint := by
      change Measurable (fun p : (ℝ≥0 × {h : FiniteActionHistory (Fin 1) //
        ChronologicalHistory h}) × Ω ↦ learnedInput p.1.1)
      exact learned_input_measurable.comp (measurable_coe_nnreal_real.comp measurable_fst.fst)
    history_progressive := fun H ↦ by
      exact learned_input_measurable.comp (measurable_coe_nnreal_real.comp
        (measurable_subtype_coe.comp measurable_fst.fst))
    common_bound := Filter.Eventually.of_forall (fun _ _ _ _ _ ↦
      ⟨1, by norm_num, fun t ht ↦ learned_input_bound t ht.1⟩) }
  nonnegative := fun _ _ _ t _ ↦ learned_input_nonnegative t
  off_sensed := fun _ _ _ _ _ i hi ↦ False.elim (hi (Finset.mem_univ i))

/-- 02.12: the initial relation and value are zero; the initial
activity and trace are 1/4. This deterministic start is F0-measurable. -/
def learnedEquationStart (G : EquationGround Ω (Fin 3)) : EquationStart G 1 1 Unit Unit :=
  ⟨fun _ ↦ learnedStart, measurable_const⟩

/-- 02.12, 02.20: every field of the admitted experiment is computed
from the explicit instance, input and start. Only a completed Brownian
probability ground is supplied, exactly as in the existing solver's contract. -/
def learnedExperiment (G : EquationGround Ω (Fin 3)) (hG : CompletedEquationGround G) :
    AdmittedExperiment Ω 1 1 Unit Unit (Fin 3) where
  mind := learnedInstance learnedNoise
  admission := learned_admission learnedNoise learned_noise_budget.1
  constant := learnedConstantNoise learnedNoise
  ground := G
  completed := hG
  world := learnedWorld G
  start := learnedEquationStart G

/-- 02.20: on the solver's common full-measure event, its actual
endogenous input is the predetermined teaching function at every nonnegative time.
The extra premises identify a realization in the full-measure event and t>=0. -/
theorem learned_actual_input (G : EquationGround Ω (Fin 3)) (hG : CompletedEquationGround G)
    (z : Ω) (hz : (learnedExperiment G hG).data.toPhysicalBrownianData.Good z)
    (t : ℝ) (ht : 0 ≤ t) :
    ((learnedExperiment G hG).data.toPhysicalBrownianData.globalData z).input t =
      learnedInput t := by
  simp only [PhysicalGlobalData.input, PhysicalNoiseData.globalData, hz, ite_true,
    max_eq_left ht]
  rfl

/-- 02.20: native IV has no qualifying focus event because the actual
attention score is zero and its threshold one, for every noisy realization.
The pulse identity is derived from attained-event certificates, not supplied. -/
theorem learned_actual_pulse (G : EquationGround Ω (Fin 3)) (hG : CompletedEquationGround G)
    (z : Ω) (t : ℝ) :
    ((learnedExperiment G hG).data.toPhysicalBrownianData.globalData z).pulse t = 0 := by
  let D := (learnedExperiment G hG).data.toPhysicalBrownianData.globalData z
  have hn (k : ℕ) : ((D.native t true).search k).event = none := by
    cases he : ((D.native t true).search k).event with
    | none => rfl
    | some p =>
      have ha := ((D.native t true).search k).attained p.1 p.2 he |>.2.2
      change 0 ≤ min (mindActivity (D.realPath p.1).val p.2 - 1/8) (0-1) at ha
      have hb := (le_min_iff.mp ha).2
      norm_num at hb
  funext i
  change nativeFocusPulse (D.native t true) t i = 0
  simp [nativeFocusPulse, hn]

/-- 02.20: each relation, activity and value matrix row has excursion
budget 10e for source levels ten; the trace row is zero. All stochastic
amplitudes remain strictly positive at the computed e. -/
theorem learned_rows (i : CoordinateIndex (Fin 1) 1 Unit Unit) :
    (∑ j : Fin 3, |baseMatrix learnedNoise i j| * (10 : ℝ)) ≤ 10*learnedNoise := by
  rcases i with i | (i | (i | i)) <;>
    simp [baseMatrix, Fin.sum_univ_succ, abs_of_pos learned_noise_budget.1,
      learned_noise_budget.1.le, mul_comm]

/-- 02.20: the builder supplies every corridor field. U=B=C=1,
zero start/input/focus error, source levels ten and dw=10e give error 1/50.
The world event is the solver's proved full-measure event; no bound,
reference, margin, control or desired behavior is assumed. -/
def learnedControl (G : EquationGround Ω (Fin 3)) (hG : CompletedEquationGround G) :
    LearningCorridorControl (learnedExperiment G hG).data.toPhysicalBrownianData
      (fun _ ↦ learnedReference) where
  U := 1
  B := 1
  C := 1
  d0 := 0
  dw := 10*learnedNoise
  Δu := 0
  Δq := 0
  εu := 0
  hU := by norm_num
  hB := by norm_num
  hC := by norm_num
  hd0 := le_rfl
  hdw := by positivity [learned_noise_budget.1]
  hΔu := le_rfl
  hΔq := le_rfl
  levels := fun _ ↦ 10
  levels_pos := fun _ ↦ by norm_num
  rows := learned_rows
  world := {z | (learnedExperiment G hG).data.toPhysicalBrownianData.Good z}
  world_measurable := ((learnedExperiment G hG).data.toPhysicalBrownianData.filtration.le 0)
    _ (physicalBrownian_good_measurable _)
  world_mass := by
    let S := (learnedExperiment G hG).data.toPhysicalBrownianData
    have : IsProbabilityMeasure S.μ := G.probability
    change 1-0 ≤ S.μ.real {z | S.Good z}
    rw [measureReal_congr (ae_eq_univ.mpr (physicalBrownian_good_ae S))]
    simp
  reference_bound := fun _ t ↦ (learned_bounds t t.property.1).2.2.2
  reference_input := fun _ t ht ↦ learned_input_bound t ht.1
  start_bound := fun _ ↦ by change ‖learnedStart.val - learnedStart.val‖ ≤ 0; simp
  input_bound := fun z hz t ht ↦ by
    rw [learned_actual_input G hG z hz t ht.1]
    exact learned_input_bound t ht.1
  input_error := fun z hz t ↦ by
    have he : (∫ s in (0:ℝ)..t,
        ‖((learnedExperiment G hG).data.toPhysicalBrownianData.globalData z).input s -
          learnedReference.input s‖) = ∫ _s in (0:ℝ)..t, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le t.property.1] at hs
      dsimp only
      rw [learned_actual_input G hG z hz s hs.1]
      change ‖learnedInput s - learnedInput s‖ = 0
      simp
    rw [he]
    simp
  focus_error := fun _ _ _ ↦ by simp [learnedReference, learned_actual_pulse]
  closure := by
    change learningCorridorError learnedDrift learned_physical_regular 1 1 1 1
      0 (10*learnedNoise) 0 0 < 1
    rw [learned_noise_budget.2]
    norm_num

/-- 02.20, 05.26: the explicit admitted learner is built from only the
completed Brownian ground. The reference and quantitative control are computed
terms; its taught link starts at zero and increases under full Equation II. -/
def learnedBuilder (G : EquationGround Ω (Fin 3)) (hG : CompletedEquationGround G) :
    AdmittedLearning Ω 1 1 Unit Unit (Fin 3) where
  experiment := learnedExperiment G hG
  horizon := learnedHorizon
  reference := fun _ ↦ learnedReference
  control := learnedControl G hG

/-- 02.20: three standard Brownian sources, level ten and horizon one
give failure at most 2/17, using exp(50)>=51. No tail or probability premise
is supplied beyond the ground used by the actual event theorem. -/
theorem learned_source_failure :
    sourceExcursionFailure learnedHorizon (fun _ : Fin 3 ↦ 10) ≤ 2/17 := by
  have he : (51 : ℝ) ≤ Real.exp 50 := by linarith [Real.add_one_le_exp (50 : ℝ)]
  have hx : Real.exp (-50) ≤ 1/51 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) he
  norm_num [sourceExcursionFailure, learnedHorizon, Fin.sum_univ_succ]
  linarith

/-- 02.20: the constructed learner's declared error is exactly 1/50,
and its declared failure is at most 2/17<1. Only the completed Brownian
ground is given; all reference and control fields have already been built. -/
theorem learned_control_bounds (G : EquationGround Ω (Fin 3)) (hG : CompletedEquationGround G) :
    (learnedControl G hG).error = 1/50 ∧
    (learnedControl G hG).failure ≤ 2/17 ∧ (learnedControl G hG).failure < 1 := by
  have hf : (learnedControl G hG).failure ≤ 2/17 := by
    apply (min_le_right _ _).trans
    change 0 + sourceExcursionFailure learnedHorizon (fun _ : Fin 3 ↦ 10) ≤ 2/17
    simpa using learned_source_failure
  exact ⟨learned_noise_budget.2, hf, by linarith⟩

/-- 02.20, 05.26: given only a completed Brownian probability ground,
the computed admitted learning run has a measurable event of mass at least
15/17 on which its full state stays within 1/50 of the nonconstant reference
throughout [0,1], remaining above awareness 1/8. Its actual self-link
starts at zero and ends above 1/10.
This is a nonempty learning-interface witness, not a coholding or count claim. -/
theorem learned_case_exists (G : EquationGround Ω (Fin 3)) (hG : CompletedEquationGround G) :
    let A := learnedBuilder G hG
    ∃ good : Set Ω, MeasurableSet good ∧ (15/17 : ℝ) ≤ G.μ.real good ∧
      ∀ z ∈ good,
        (∀ t ∈ Icc (0:ℝ) 1,
          ‖(A.experiment.data.toPhysicalBrownianData.globalData z).state t -
            learnedState t‖ ≤ 1/50 ∧
          A.experiment.mind.reads.awarenessBar <
            mindActivity ((A.experiment.data.toPhysicalBrownianData.globalData z).state t) 0) ∧
        mindRelation ((A.experiment.data.toPhysicalBrownianData.globalData z).state 0) 0 0 = 0 ∧
        (1/10 : ℝ) <
          mindRelation ((A.experiment.data.toPhysicalBrownianData.globalData z).state 1) 0 0 := by
  let S := (learnedExperiment G hG).data.toPhysicalBrownianData
  have : IsProbabilityMeasure S.μ := G.probability
  obtain ⟨good, hmeas, hmass, hpath, -⟩ := physical_learning_event S
    (fun _ ↦ learnedReference) (learnedControl G hG)
  refine ⟨good, hmeas, ?_, ?_⟩
  · have hf := (learned_control_bounds G hG).2.1
    change 1-(learnedControl G hG).failure ≤ G.μ.real good at hmass
    linarith
  · intro z hz
    have hb (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
        ‖(S.globalData z).state t - learnedState t‖ ≤ 1/50 := by
      have hp := (hpath z hz t ht).1
      rw [(learned_control_bounds G hG).1] at hp
      change ‖(S.globalData z).state t - learnedPath.IccExtend
        learnedHorizon.coe_nonneg t‖ ≤ 1/50 at hp
      have he : learnedPath.IccExtend learnedHorizon.coe_nonneg t = learnedState t :=
        IccExtend_of_mem learnedHorizon.coe_nonneg (fun t ↦ learnedPath t) ht
      rw [he] at hp
      exact hp
    refine ⟨fun t ht ↦ ⟨hb t ht, ?_⟩, ?_, ?_⟩
    · have hc := norm_le_pi_norm ((S.globalData z).state t - learnedState t) (.inr (.inl 0))
      have he : |mindActivity ((S.globalData z).state t) 0 - 1/4| ≤ 1/50 :=
        hc.trans (hb t ht)
      have hl := (abs_le.mp he).1
      change (1/8 : ℝ) < mindActivity ((S.globalData z).state t) 0
      linarith
    · rw [physicalGlobal_state_zero]
      change learnedLink 0 = 0
      exact learned_link_acquired.1
    · have hend := hb 1 (by norm_num)
      have hc := norm_le_pi_norm ((S.globalData z).state 1 - learnedState 1) (.inl (0,0))
      have he : |mindRelation ((S.globalData z).state 1) 0 0 - learnedLink 1| ≤ 1/50 :=
        hc.trans hend
      have hl := (abs_le.mp he).1
      have hw := learned_link_acquired.2
      change (1/10 : ℝ) < mindRelation ((S.globalData z).state 1) 0 0
      linarith

end
end MindFormal
