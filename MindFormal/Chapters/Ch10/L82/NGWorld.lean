import MindFormal.Chapters.Ch10.L82.NGPrimitive
import MindFormal.Example.TaskPreparations.Returns
import MindFormal.Run.SupportRecords

set_option linter.style.header false
set_option linter.style.whitespace false

/-! Explicit finite teaching/checking/token calendars on the native world
interface. Returned inputs read the last actual strict-past action. The
world is defined for every history, including paths outside a certificate. -/
namespace MindFormal.Logic.L82.NG1
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

def stage (teachingEnd checkingEnd t : ℝ) : Fin 3 :=
  if t < teachingEnd then 0 else if t < checkingEnd then 1 else 2

theorem stage_measurable (teachingEnd checkingEnd : ℝ) :
    Measurable (stage teachingEnd checkingEnd) := by
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
    measurable_const (Measurable.ite (measurableSet_lt measurable_id measurable_const)
      measurable_const measurable_const)

/-- Stage 0 pairs the predicted thought with its predictor and token.
Stage 1 supplies the predictor and omission word without Q presentation.
Stage 2 presents the named token and the word together. -/
def presentation (phase : Fin 3) (i : Content) : ℝ :=
  if phase=0 then (if i=checkPort ∨ i=thought ∨ i=token then 1 else 0)
  else if phase=1 then (if i=checkPort ∨ i=negativeWord then 1 else 0)
  else (if i=token ∨ i=negativeWord then 1 else 0)

theorem presentation_bounds (phase : Fin 3) (i : Content) :
    presentation phase i ∈ Icc (0:ℝ) 1 := by
  unfold presentation
  split_ifs <;> norm_num

theorem teaching_inputs :
    presentation 0 checkPort=1 ∧ presentation 0 thought=1 ∧ presentation 0 token=1 := by
  norm_num [presentation]

theorem omission_inputs :
    presentation 1 checkPort=1 ∧ presentation 1 thought=0 ∧
      presentation 1 negativeWord=1 := by
  norm_num [presentation,checkPort,thought,token,negativeWord]

theorem token_inputs :
    presentation 2 token=1 ∧ presentation 2 negativeWord=1 ∧ presentation 2 thought=0 := by
  norm_num [presentation,checkPort,thought,token,negativeWord]

theorem negative_candidate_unpresented (phase : Fin 3) :
    presentation phase negativeThought=0 := by
  norm_num [presentation,negativeThought,checkPort,thought,token,negativeWord]

/-- A check returns a small cue to the omission word and the completion
port. Other labels have their own received returns; no truth label enters. -/
def returnInput (ε : ℝ) (mark : Content ⊕ Unit) (i : Content) : ℝ :=
  match mark with
  | .inr _ => 0
  | .inl j =>
      if j=checkPort then (if i=negativeWord ∨ i=donePort then ε else 0)
      else if j=thought then (if i=token then ε/2 else 0)
      else if j=negativeThought then (if i=checkPort then ε else 0)
      else 0

theorem returnInput_bounds {ε : ℝ} (hε : 0 ≤ ε) (mark : Content ⊕ Unit) (i : Content) :
    returnInput ε mark i ∈ Icc (0:ℝ) ε := by
  cases mark with
  | inr _ => exact ⟨le_rfl,hε⟩
  | inl j =>
    dsimp only [returnInput]
    split_ifs <;> constructor <;> linarith

theorem check_return (ε : ℝ) :
    returnInput ε (.inl checkPort) negativeWord=ε ∧
      returnInput ε (.inl checkPort) donePort=ε := by
  norm_num [returnInput]

theorem no_negative_presentation (ε : ℝ) (mark : Content ⊕ Unit) :
    returnInput ε mark negativeThought=0 := by
  cases mark with
  | inr _ => rfl
  | inl j =>
    norm_num [returnInput,negativeThought,negativeWord,donePort,checkPort,token]

def input (ε teachingEnd checkingEnd duration t : ℝ)
    (h : FiniteActionHistory Content) (i : Content) : ℝ :=
  presentation (stage teachingEnd checkingEnd t) i +
    returnInput ε (TaskPreparations.pulseMark duration t h) i

theorem input_bounds {ε : ℝ} (hε : 0 ≤ ε)
    (teachingEnd checkingEnd duration t : ℝ) (h : FiniteActionHistory Content) (i : Content) :
    input ε teachingEnd checkingEnd duration t h i ∈ Icc (0:ℝ) (1+ε) := by
  have hb := presentation_bounds (stage teachingEnd checkingEnd t) i
  have hr := returnInput_bounds hε (TaskPreparations.pulseMark duration t h) i
  exact ⟨add_nonneg hb.1 hr.1,add_le_add hb.2 hr.2⟩

theorem input_norm {ε : ℝ} (hε : 0 ≤ ε)
    (teachingEnd checkingEnd duration t : ℝ) (h : FiniteActionHistory Content) :
    ‖input ε teachingEnd checkingEnd duration t h‖ ≤ 1+ε := by
  apply (pi_norm_le_iff_of_nonneg (by linarith)).mpr
  intro i
  rw [Real.norm_eq_abs,abs_of_nonneg (input_bounds hε _ _ _ _ _ i).1]
  exact (input_bounds hε _ _ _ _ _ i).2

theorem input_negative_candidate (ε teachingEnd checkingEnd duration t : ℝ)
    (h : FiniteActionHistory Content) :
    input ε teachingEnd checkingEnd duration t h negativeThought=0 := by
  simp only [input,negative_candidate_unpresented,no_negative_presentation,add_zero]

theorem input_measurable (ε teachingEnd checkingEnd duration : ℝ) :
    Measurable (fun p : ℝ × FiniteActionHistory Content ↦
      input ε teachingEnd checkingEnd duration p.1 (actionPast p.1 p.2)) := by
  apply Measurable.of_eval
  intro i
  refine Measurable.add ?_ ?_
  · exact (measurable_of_finite (fun phase ↦ presentation phase i)).comp
      ((stage_measurable teachingEnd checkingEnd).comp measurable_fst)
  · exact (measurable_of_finite (fun mark ↦ returnInput ε mark i)).comp
      ((TaskPreparations.pulseMark_measurable duration).comp
        (measurable_fst.prodMk actionPast_measurable))

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The input bound is uniform before all histories. The received input
uses the strict past, so the new action is not its own cause. -/
def world (ε : ℝ) (hε : 0 < ε) (G : EquationGround Ω Coord)
    (teachingEnd checkingEnd duration : ℝ) : ConstructedWorld (mind ε hε) G where
  world := fun t h _ ↦ input ε teachingEnd checkingEnd duration t h
  causal := {
    joint := by
      have hp : Measurable (fun p :
          (ℝ≥0 × {h : FiniteActionHistory Content // ChronologicalHistory h}) × Ω ↦
          ((p.1.1:ℝ),p.1.2.val)) :=
        (measurable_coe_nnreal_real.comp measurable_fst.fst).prodMk
          (measurable_subtype_coe.comp measurable_fst.snd)
      exact (input_measurable ε teachingEnd checkingEnd duration).comp hp
    history_progressive := fun H ↦ by
      have hp : Measurable[(inferInstance : MeasurableSpace
          (Iic H × {h : FiniteActionHistory Content // ChronologicalHistory h})).prod
          (G.filtration H)] (fun p :
          (Iic H × {h : FiniteActionHistory Content // ChronologicalHistory h}) × Ω ↦
          (((p.1.1:ℝ≥0):ℝ),p.1.2.val)) :=
        (measurable_coe_nnreal_real.comp
          (measurable_subtype_coe.comp measurable_fst.fst)).prodMk
            (measurable_subtype_coe.comp measurable_fst.snd)
      exact (input_measurable ε teachingEnd checkingEnd duration).comp hp
    common_bound := Filter.Eventually.of_forall fun _ _ _ _ _ ↦
      ⟨1+ε,by linarith,fun _ _ ↦ input_norm hε.le _ _ _ _ _⟩ }
  nonnegative := fun _ _ _ _ _ i ↦ (input_bounds hε.le _ _ _ _ _ i).1
  off_sensed := fun _ _ _ _ _ i hi ↦ False.elim (hi (Finset.mem_univ i))

def experiment (ε : ℝ) (hε : 0 < ε) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (H : ℝ≥0)
    (teachingEnd checkingEnd duration : ℝ) : StateExperiment Ω 6 2 Unit Unit Coord :=
  { PageFamily.experimentWorld (parameters ε hε) G hG H
      (world ε hε G teachingEnd checkingEnd duration) with
    start := ⟨fun _ ↦ start,measurable_const⟩
    start_sq := by
      change MemLp (fun _ : Ω ↦ start.val) 2 G.μ
      let := G.probability
      exact memLp_const _ }

theorem own_start (ε : ℝ) (hε : 0 < ε) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (H : ℝ≥0)
    (teachingEnd checkingEnd duration : ℝ) (ω : Ω) :
    ((experiment ε hε G hG H teachingEnd checkingEnd duration).supportHistory ω).state 0 =
      start.val := by
  rw [physicalGlobal_state_zero]
  rfl

/-- This identity includes every native return and every later act.
It follows from the same world's own history, with no event agreement premise. -/
theorem own_input (ε : ℝ) (hε : 0 < ε) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (H R : ℝ≥0)
    (teachingEnd checkingEnd duration : ℝ) (ω : Ω)
    (hω : let E := experiment ε hε G hG H teachingEnd checkingEnd duration
      E.own.data.toPhysicalNoiseData.Good ω)
    (t : ℝ) (ht : t ∈ Icc 0 (R:ℝ)) :
    let E := experiment ε hε G hG H teachingEnd checkingEnd duration
    (E.supportHistory ω).input t =
      input ε teachingEnd checkingEnd duration t
        (actionPast t ((((E.supportHistory ω).toFinite R).coupledHistory false).val)) := by
  dsimp only
  let E := experiment ε hε G hG H teachingEnd checkingEnd duration
  let P := E.supportHistory ω
  rw [physicalGlobal_input_eq P R t ht]
  unfold PhysicalWorld.input
  rw [max_eq_left ht.1]
  change (if E.own.data.toPhysicalNoiseData.Good ω then _ else 0)=_
  rw [ite_eq_left hω]
  rfl

end
end MindFormal.Logic.L82.NG1
