import MindFormal.Example.LearnedWitness
set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal Topology

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- 02.20: a teaching input's compact-horizon norm, computed from the
input function and horizon. It is finite without a separately supplied bound. -/
def teachingInputRadius (H : ℝ≥0) (u : C(ℝ, Fin N → ℝ)) : ℝ :=
  ‖(⟨fun t : HorizonTime (H : ℝ) ↦ u t,
    u.continuous.comp continuous_subtype_val⟩ : C(HorizonTime (H : ℝ), Fin N → ℝ))‖

/-- 02.20: the computed input radius bounds every input value on its
finite horizon. The only hypothesis locates the evaluated time. -/
theorem teaching_input_radius_bound (H : ℝ≥0) (u : C(ℝ, Fin N → ℝ))
    (t : ℝ) (ht : t ∈ Icc 0 (H : ℝ)) : ‖u t‖ ≤ teachingInputRadius H u := by
  exact ContinuousMap.norm_coe_le_norm
    (⟨fun s : HorizonTime (H : ℝ) ↦ u s,
      u.continuous.comp continuous_subtype_val⟩ : C(HorizonTime (H : ℝ), Fin N → ℝ)) ⟨t, ht⟩

/-- 02.20: from physical coefficients, nonnegative trace rates, a
physical start and a continuous nonnegative teaching input, the full noiseless
I/II/III/D4 solution with zero prescribed focus exists uniquely on any finite
horizon. Only primitive conditions are premises; the input bound is computed. -/
theorem teaching_solution_exists (d : MindDriftData (Fin N) n T Λ)
    (hd : PhysicalCoefficientRegularity d) (hr : ∀ l, 0 ≤ d.rate l)
    (H : ℝ≥0) (u : C(ℝ, Fin N → ℝ))
    (hu : ∀ t ∈ Icc 0 (H : ℝ), 0 ≤ u t) (start : PhysicalState N n T Λ) :
    ∃! x : C(HorizonTime (H : ℝ), MindState (Fin N) n T Λ),
      PhysicalFixedSolution H.coe_nonneg d u (fun _ ↦ 0) start.val 0 x := by
  exact physicalDrift_nonexplosion d hd hr H.coe_nonneg (norm_nonneg _)
    u (fun _ ↦ 0) u.continuous.measurable measurable_const
    (teaching_input_radius_bound H u) hu (fun _ _ _ ↦ by simp)
    start.val start.property 0 rfl (fun _ _ _ ↦ rfl)

/-- 02.20: a general reference constructor from primitive drift data,
continuous nonnegative teaching input, physical start and horizon. It computes
the complete changing solution, its physicality and integrated equation.
Focus is prescribed zero here; a noisy application must separately derive its
native pulse agreement or pay its focus discrepancy, as learnedBuilder does. -/
def learningReferenceFromInput (d : MindDriftData (Fin N) n T Λ)
    (hd : PhysicalCoefficientRegularity d) (hr : ∀ l, 0 ≤ d.rate l)
    (H : ℝ≥0) (u : C(ℝ, Fin N → ℝ))
    (hu : ∀ t ∈ Icc 0 (H : ℝ), 0 ≤ u t) (start : PhysicalState N n T Λ) :
    LearningReference d H :=
  let h := teaching_solution_exists d hd hr H u hu start
  { start := start
    input := u
    mode := fun _ ↦ 0
    input_measurable := u.continuous.measurable
    mode_measurable := measurable_const
    input_nonnegative := hu
    mode_binary := fun _ _ _ ↦ by simp
    path := h.choose
    physical := h.choose_spec.1.2.1
    integrable := h.choose_spec.1.2.2.choose
    equation := h.choose_spec.1.2.2.choose_spec }

/-- 02.20: the constructed reference has a computed finite full-state
radius, its continuous-map norm. This is an output bound on every time,
not an assumed trajectory enclosure. The inputs are physical coefficient regularity,
nonnegative rates, horizon, continuous nonnegative input, physical start and a horizon point. -/
theorem built_reference_bound (d : MindDriftData (Fin N) n T Λ)
    (hd : PhysicalCoefficientRegularity d) (hr : ∀ l, 0 ≤ d.rate l)
    (H : ℝ≥0) (u : C(ℝ, Fin N → ℝ))
    (hu : ∀ t ∈ Icc 0 (H : ℝ), 0 ≤ u t) (start : PhysicalState N n T Λ)
    (t : HorizonTime (H : ℝ)) :
    ‖(learningReferenceFromInput d hd hr H u hu start).path t‖ ≤
      ‖(learningReferenceFromInput d hd hr H u hu start).path‖ := by
  exact ContinuousMap.norm_coe_le_norm _ t

/-- 02.20: instantiate the general constructor with the explicit
teaching program; this uses only the primitive input and start, not the
previously verified closed-form path. -/
def learnedConstructedReference : LearningReference learnedDrift learnedHorizon :=
  learningReferenceFromInput learnedDrift learned_physical_regular (fun _ ↦ by
    norm_num [learnedDrift, learnedInstance, baseInstance, EquationInstance.drift])
    learnedHorizon ⟨learnedInput, by unfold learnedInput learnedLink; fun_prop⟩
    (fun t _ ↦ learned_input_nonnegative t) learnedStart

/-- 02.20, 05.26: the general primitive-input solver produces exactly
the closed-form taught trajectory. Uniqueness identifies it, so the explicit
nonconstant case is an instance of the general constructor, not a path premise. -/
theorem learned_constructed_path : learnedConstructedReference.path = learnedPath := by
  let u : C(ℝ, Fin 1 → ℝ) := ⟨learnedInput, by unfold learnedInput learnedLink; fun_prop⟩
  let hr : ∀ l, 0 ≤ learnedDrift.rate l := fun _ ↦ by
    norm_num [learnedDrift, learnedInstance, baseInstance, EquationInstance.drift]
  let hu : ∀ t ∈ Icc 0 (learnedHorizon : ℝ), 0 ≤ u t :=
    fun t _ ↦ learned_input_nonnegative t
  have h := teaching_solution_exists learnedDrift learned_physical_regular hr
    learnedHorizon u hu learnedStart
  have hp : PhysicalFixedSolution learnedHorizon.coe_nonneg learnedDrift u
      (fun _ ↦ 0) learnedStart.val 0 learnedPath := by
    refine ⟨rfl, learnedReference.physical, learned_integrable, ?_⟩
    exact learnedReference.equation
  exact (h.choose_spec.2 learnedPath hp).symm

/-- 02.20: every data field of the general constructor agrees with
the explicit reference, using uniqueness for the path and proof irrelevance
for the certificates. No new hypothesis identifies these two references. -/
theorem learned_constructed_reference : learnedConstructedReference = learnedReference := by
  have hp := learned_constructed_path
  unfold learnedConstructedReference learningReferenceFromInput learnedReference at *
  dsimp only at hp ⊢
  congr 1

/-- 02.20, 05.26: the admitted learner using the GENERAL input-to-reference
constructor. All control fields transfer by the proved identity, so this term
still takes only a completed Brownian ground, with no supplied trajectory or bound. -/
def learnedConstructedBuilder {Ω : Type*} [MeasurableSpace Ω]
    (G : EquationGround Ω (Fin 3)) (hG : CompletedEquationGround G) :
    AdmittedLearning Ω 1 1 Unit Unit (Fin 3) where
  experiment := learnedExperiment G hG
  horizon := learnedHorizon
  reference := fun _ ↦ learnedConstructedReference
  control := by
    rw [learned_constructed_reference]
    exact learnedControl G hG

/-- 02.20, 05.26: the GENERAL builder's actual admitted run has mass
at least 15/17 of trajectories within 1/50 of the explicit taught state for
all of [0,1], above awareness 1/8, starting with a zero self-link and ending above 1/10.
Only the completed Brownian probability ground is supplied. This does not
assert any two-item behavioral comparison. -/
theorem learned_constructed_case {Ω : Type*} [MeasurableSpace Ω]
    (G : EquationGround Ω (Fin 3)) (hG : CompletedEquationGround G) :
    let A := learnedConstructedBuilder G hG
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
  exact learned_case_exists G hG

end
end MindFormal
