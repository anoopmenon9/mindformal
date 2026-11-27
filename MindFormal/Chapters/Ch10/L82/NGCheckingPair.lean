import MindFormal.Chapters.Ch10.L82.NGObservation

set_option linter.style.header false
set_option linter.style.whitespace false

/-! Opposite task interpretations on one constructed complete checking
experiment. Checking actions and all their received returns remain in the
observation. The source's information floor is proved for any measurable
negative answer, including a completed native-report event. -/
namespace MindFormal.Logic.L82.NG1
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The truth labels are external task interpretation. Neither label
is a received input, focus pulse, value coordinate or coefficient. -/
def checkingTask (answer : Bool) (ε : ℝ) (hε : 0 < ε) (duration : ℝ)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    AnnotatedExperiment (Ω := Ω) (N := 6) (n := 2) (T := Unit) (Λ := Unit) (J := Coord) where
  physical := acquiredExperiment ε hε duration G hG
  truth := fun i ↦ if i=thought then answer else if i=negativeThought then !answer else false

theorem checking_task_opposite (ε : ℝ) (hε : 0 < ε) (duration : ℝ)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    (checkingTask false ε hε duration G hG).truth thought=false ∧
      (checkingTask true ε hε duration G hG).truth thought=true ∧
      (checkingTask false ε hε duration G hG).truth negativeThought=true ∧
      (checkingTask true ε hε duration G hG).truth negativeThought=false := by
  norm_num [checkingTask,thought,negativeThought]

def checkingObservation (answer : Bool) (ε : ℝ) (hε : 0 < ε) (duration : ℝ)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :=
  observation (checkingTask answer ε hε duration G hG).physical
    (constructionHorizon ε hε duration)

theorem checking_observation_measurable (answer : Bool) (ε : ℝ) (hε : 0 < ε)
    (duration : ℝ) (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    Measurable (checkingObservation answer ε hε duration G hG) :=
  acquired_observation_measurable ε hε duration G hG

theorem checking_observations_equal (ε : ℝ) (hε : 0 < ε) (duration : ℝ)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    checkingObservation false ε hε duration G hG=
      checkingObservation true ε hε duration G hG := rfl

def checkingLaw (answer : Bool) (ε : ℝ) (hε : 0 < ε) (duration : ℝ)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    Measure (Observation (constructionHorizon ε hε duration)) :=
  G.μ.map (checkingObservation answer ε hε duration G hG)

theorem checking_law_probability (answer : Bool) (ε : ℝ) (hε : 0 < ε)
    (duration : ℝ) (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    IsProbabilityMeasure (checkingLaw answer ε hε duration G hG) := by
  let := G.probability
  exact (Measure.isProbabilityMeasure_map_iff
    (checking_observation_measurable answer ε hε duration G hG).aemeasurable).mpr
      (by infer_instance)

theorem checking_laws_equal (ε : ℝ) (hε : 0 < ε) (duration : ℝ)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    checkingLaw false ε hε duration G hG=checkingLaw true ε hε duration G hG := rfl

/-- NG1.3 uses the complete record's laws. It does not follow from
equality of the positive activity alone, nor from a shared noise marginal. -/
theorem ng_error_floor {Y : Type*} [MeasurableSpace Y] (μ ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (A : Set Y) (hA : MeasurableSet A)
    (εnegative εpositive : ℝ) (hnegative : μ.real Aᶜ≤εnegative)
    (hpositive : ν.real A≤εpositive) :
    1-L79.eventTV μ ν≤εnegative+εpositive := by
  have hc := probReal_add_probReal_compl (μ := μ) hA
  have ht := (abs_le.mp (L79.event_le_tv μ ν A hA)).2
  linarith

theorem ng_required_separation {Y : Type*} [MeasurableSpace Y] (μ ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (A : Set Y) (hA : MeasurableSet A)
    (ε : ℝ) (hnegative : μ.real Aᶜ≤ε) (hpositive : ν.real A≤ε) :
    1-2*ε≤L79.eventTV μ ν := by
  have h := ng_error_floor μ ν A hA ε ε hnegative hpositive
  linarith

/-- Counting failure to finish as error can only strengthen this floor.
The two success sets need only be disjoint, not exhaustive. -/
theorem checking_pair_error_floor (ε : ℝ) (hε : 0 < ε) (duration : ℝ)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (negative positive : Set (Observation (constructionHorizon ε hε duration)))
    (hn : MeasurableSet negative) (hp : MeasurableSet positive)
    (hdisjoint : Disjoint negative positive) :
    1≤(checkingLaw false ε hε duration G hG).real negativeᶜ+
      (checkingLaw true ε hε duration G hG).real positiveᶜ := by
  let := checking_law_probability false ε hε duration G hG
  let := checking_law_probability true ε hε duration G hG
  exact equal_law_errors _ _ (checking_laws_equal ε hε duration G hG) hn hp hdisjoint

theorem checking_pair_max_error (ε : ℝ) (hε : 0 < ε) (duration : ℝ)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (negative positive : Set (Observation (constructionHorizon ε hε duration)))
    (hn : MeasurableSet negative) (hp : MeasurableSet positive)
    (hdisjoint : Disjoint negative positive) :
    (1/2:ℝ)≤ max ((checkingLaw false ε hε duration G hG).real negativeᶜ)
      ((checkingLaw true ε hε duration G hG).real positiveᶜ) := by
  have h := checking_pair_error_floor ε hε duration G hG negative positive hn hp hdisjoint
  have h₀ := le_max_left ((checkingLaw false ε hε duration G hG).real negativeᶜ)
    ((checkingLaw true ε hε duration G hG).real positiveᶜ)
  have h₁ := le_max_right ((checkingLaw false ε hε duration G hG).real negativeᶜ)
    ((checkingLaw true ε hε duration G hG).real positiveᶜ)
  linarith

/-- Randomized readers also have the exact equal-prior half ceiling.
The observation includes input-changing check returns on the original run. -/
theorem checking_pair_optimal_accuracy (ε : ℝ) (hε : 0 < ε) (duration : ℝ)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    L79.eventTV (checkingLaw false ε hε duration G hG)
      (checkingLaw true ε hε duration G hG)=0 ∧
    L79.optimalAccuracy (checkingLaw false ε hε duration G hG)
      (checkingLaw true ε hε duration G hG)=1/2 := by
  let := checking_law_probability false ε hε duration G hG
  rw [← checking_laws_equal ε hε duration G hG]
  exact ⟨L79.tv_self _,L79.optimal_self _⟩

namespace Observation

def received {H : ℝ≥0} (o : Observation H) := o.2.1
def records {H : ℝ≥0} (o : Observation H) := o.2.2.2.2.2.1

theorem received_measurable (H : ℝ≥0) : Measurable (received (H := H)) := measurable_snd.fst
theorem records_measurable (H : ℝ≥0) : Measurable (records (H := H)) := by
  exact measurable_snd.snd.snd.snd.snd.fst

end Observation

def negativeNativeReport (H : ℝ≥0) : Set (Observation H) :=
  {o | ∃ k,(o.records false k).2=Sum.inl negativeThought}

theorem negative_native_report_measurable (H : ℝ≥0) :
    MeasurableSet (negativeNativeReport H) := by
  simp only [negativeNativeReport,ofPred_exists]
  apply MeasurableSet.iUnion
  intro k
  exact measurableSet_eq_fun (((measurable_pi_apply k).comp
    ((measurable_pi_apply false).comp (Observation.records_measurable H))).snd) measurable_const

/-- In this explicit prefix, neither interpretation obtains a negative
native report. Its silence is the same actual record in both tasks. -/
theorem checking_negative_report_absent (answer : Bool) (ε : ℝ) (hε : 0 < ε)
    (duration : ℝ) (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (ω : Ω) :
    checkingObservation answer ε hε duration G hG ω ∉
      negativeNativeReport (constructionHorizon ε hε duration) := by
  rintro ⟨k,hk⟩
  change ((acquiredExperiment ε hε duration G hG).supportRecord
    (constructionHorizon ε hε duration) false k ω).2=Sum.inl negativeThought at hk
  have hr := acquired_complete_prefix_records ε hε duration G hG ω false
  cases k with
  | zero =>
    rw [hr.1] at hk
    norm_num [checkPort,negativeThought] at hk
  | succ k =>
    rw [hr.2.1 k] at hk
    simp [emptyActionSlot] at hk

theorem checking_negative_report_probability (answer : Bool) (ε : ℝ) (hε : 0 < ε)
    (duration : ℝ) (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    (checkingLaw answer ε hε duration G hG).real
      (negativeNativeReport (constructionHorizon ε hε duration))=0 := by
  have he : (checkingObservation answer ε hε duration G hG) ⁻¹'
      negativeNativeReport (constructionHorizon ε hε duration)=∅ := by
    ext ω
    simp only [mem_preimage,mem_empty_iff_false,iff_false]
    exact checking_negative_report_absent answer ε hε duration G hG ω
  unfold checkingLaw
  rw [measureReal_def,Measure.map_apply (checking_observation_measurable answer ε hε duration G hG)
    (negative_native_report_measurable _),he,measure_empty,ENNReal.toReal_zero]

end
end MindFormal.Logic.L82.NG1
