import MindFormal.Chapters.Ch10.L82.NGInformativeObservation

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

/-! Exact observation-law separation for the constructed informative
checking protocol. The received answer is a positive distinction in
experience. No learned negative meaning, native answer act or completed
mentioned-card record is inferred from this separation. -/
namespace MindFormal.Logic.L82.NG1
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω]

def informativeLaw (answer : Bool) (ε : ℝ) (hε : 0<ε)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    Measure (Observation (informativeHorizon ε hε)) :=
  G.μ.map (observation (informativeExperiment answer ε hε G hG) (informativeHorizon ε hε))

theorem informative_law_probability (answer : Bool) (ε : ℝ) (hε : 0<ε)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    IsProbabilityMeasure (informativeLaw answer ε hε G hG) := by
  let := G.probability
  exact (Measure.isProbabilityMeasure_map_iff
    (informative_observation_measurable answer ε hε G hG).aemeasurable).mpr
      (by infer_instance)

def positiveReturnEvent (ε : ℝ) (hε : 0<ε) :
    Set (Observation (informativeHorizon ε hε)) :=
  {o | 0<o.received (probe ε hε) thought}

theorem positive_return_event_measurable (ε : ℝ) (hε : 0<ε) :
    MeasurableSet (positiveReturnEvent ε hε) := by
  exact measurableSet_lt measurable_const ((measurable_pi_apply thought).comp
    ((measurable_pi_apply (probe ε hε)).comp (Observation.received_measurable _)))

theorem informative_positive_preimage (answer : Bool) (ε : ℝ) (hε : 0<ε)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    (observation (informativeExperiment answer ε hε G hG) (informativeHorizon ε hε)) ⁻¹'
        positiveReturnEvent ε hε =ᵐ[G.μ] (if answer then univ else ∅) := by
  let S := (informativeExperiment answer ε hε G hG).own.data.toPhysicalNoiseData
  have hg : ∀ᵐ ω ∂G.μ,S.Good ω := physicalBrownian_good_ae S
  filter_upwards [hg] with ω hω
  have hr := (informative_received_answer answer ε hε G hG ω hω).1
  apply propext
  change (0<((informativeExperiment answer ε hε G hG).supportHistory ω).input
    (probeTime ε hε) thought) ↔ ω ∈ (if answer then univ else ∅)
  rw [hr]
  cases answer <;> simp [hε]

/-- The differing return is present with probability one on the original
completed ground. No extra probability estimate or selected future event
changes the source distribution. -/
theorem informative_positive_mass (answer : Bool) (ε : ℝ) (hε : 0<ε)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    (informativeLaw answer ε hε G hG).real (positiveReturnEvent ε hε)=
      (if answer then 1 else 0) := by
  let := G.probability
  unfold informativeLaw
  rw [measureReal_def,Measure.map_apply
    (informative_observation_measurable answer ε hε G hG)
    (positive_return_event_measurable ε hε),
    measure_congr (informative_positive_preimage answer ε hε G hG)]
  cases answer <;> simp

/-- TV is one for the complete observations, although the instance,
start and noise have not changed. The changed received checking return
is exactly what distinguishes this pair from the blind pair. -/
theorem informative_total_variation (ε : ℝ) (hε : 0<ε)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    L79.eventTV (informativeLaw false ε hε G hG) (informativeLaw true ε hε G hG)=1 := by
  let := informative_law_probability false ε hε G hG
  let := informative_law_probability true ε hε G hG
  have hl := L79.event_le_tv (informativeLaw false ε hε G hG)
    (informativeLaw true ε hε G hG) (positiveReturnEvent ε hε)
      (positive_return_event_measurable ε hε)
  rw [informative_positive_mass,informative_positive_mass] at hl
  norm_num at hl
  apply le_antisymm ?_ hl
  apply csSup_le (L79.eventTV_nonempty _ _)
  rintro d ⟨A,_,rfl⟩
  have h₀ : 0≤(informativeLaw false ε hε G hG).real A := measureReal_nonneg
  have h₁ : 0≤(informativeLaw true ε hε G hG).real A := measureReal_nonneg
  have h₂ : (informativeLaw false ε hε G hG).real A≤1 := measureReal_le_one
  have h₃ : (informativeLaw true ε hε G hG).real A≤1 := measureReal_le_one
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- A declared measurable decoder of the received check can have zero
error. This decoder reads experience; it is not a new equation-defined
negative thought, trained response or native completion. -/
theorem informative_decoding_errors (ε : ℝ) (hε : 0<ε)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    (informativeLaw false ε hε G hG).real (positiveReturnEvent ε hε)=0 ∧
      (informativeLaw true ε hε G hG).real (positiveReturnEvent ε hε)ᶜ=0 := by
  let := informative_law_probability true ε hε G hG
  refine ⟨by simpa using informative_positive_mass false ε hε G hG,?_⟩
  have hc := probReal_add_probReal_compl (μ := informativeLaw true ε hε G hG)
    (positive_return_event_measurable ε hε)
  rw [informative_positive_mass] at hc
  norm_num at hc ⊢
  linarith

theorem informative_negative_return_positive (ε : ℝ) (hε : 0<ε)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    ∀ᵐ ω ∂G.μ,0<((informativeExperiment false ε hε G hG).supportHistory ω).input
      (probeTime ε hε) negativeThought := by
  let S := (informativeExperiment false ε hε G hG).own.data.toPhysicalNoiseData
  have hg : ∀ᵐ ω ∂G.μ,S.Good ω := physicalBrownian_good_ae S
  filter_upwards [hg] with ω hω
  have hr := (informative_received_answer false ε hε G hG ω hω).2
  simpa only [Bool.false_eq_true,↓reduceIte,hr] using hε

/-- One admitted physical family exhibits both information regimes.
The first pair includes an actual check with identical received returns;
the second pair changes those returns and has fully separated laws. -/
theorem blind_and_informative_cases (ε : ℝ) (hε : 0<ε)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    L79.eventTV (checkingLaw false ε hε informativeDuration G hG)
      (checkingLaw true ε hε informativeDuration G hG)=0 ∧
    L79.eventTV (informativeLaw false ε hε G hG) (informativeLaw true ε hε G hG)=1 :=
  ⟨(checking_pair_optimal_accuracy ε hε informativeDuration G hG).1,
    informative_total_variation ε hε G hG⟩

end
end MindFormal.Logic.L82.NG1
