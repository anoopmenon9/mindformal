import MindFormal.Equations.RationalMind
import MindFormal.Chapters.Ch12.Nonclosure
set_option linter.style.header false

/-! Preparation-level controls from PF1.4 and VN9.5. These are statements
about admitted coefficients and physical entering states. No incidence of
a native response, and no acquisition of these preparations, is asserted. -/
namespace MindFormal.Judgment.Preparation
noncomputable section
open Set
open scoped BigOperators

/-- Three contents: on-time/answer, alternative, and recalled delay/fee.
The two value elements have different learning rates. Both relation writers,
surprise-dependent gain, value-sensitive reads and all required noise rows
are retained. -/
def data : RationalMind 3 2 Unit Unit Unit where
  horizons := [()]
  rates := [()]
  ν := 1
  σ := 1
  g := 1 / 10
  β := 1 / 2
  η := ![1, 2]
  τ := fun _ ↦ 1
  rate := fun _ ↦ 1
  driveInput := 1
  driveFocus := 1
  residue := fun _ ↦ 1 / 10
  presence := fun _ ↦ 1
  delivery := fun b _ ↦ if b = 0 then 1 else 2
  response := fun b c ↦ if b = c then 1 else 0
  gainFloor := 1
  gainWeight := fun _ _ ↦ 1 / 10
  gainCap := 1
  sensed := Finset.univ
  primary := {2}
  attentionActivity := 1
  attentionValue := fun b _ ↦ if b = 0 then 1 else -1
  outputActivity := 1
  outputValue := fun b _ ↦ if b = 0 then 1 else -1
  outputs := ![true, true, false]
  awarenessBar := 1 / 20
  attentionBar := 1 / 20
  actionBar := 1 / 20
  pause := fun _ ↦ 1
  loading := fun c _ ↦ match c with
    | .inr (.inr (.inr _)) => 0
    | _ => 1
  start := fun _ ↦ 0
  schedule := []

theorem admissible : data.Admissible := by
  constructor <;> norm_num [data, Fin.forall_fin_succ]

def controlMind : EquationInstance 3 2 Unit Unit Unit := data.toInstance admissible 1

theorem admission : InstanceAdmission controlMind :=
  RationalMind.admission data admissible zero_lt_one

/-- The sender is active in every preparation, including the one with no
current external delay cue. An inhibitory incoming edge is a preparation
parameter; traces, both value elements and all other coordinates are matched. -/
def state (inhibition : ℝ) : PhysicalState 3 2 Unit Unit :=
  ⟨fun c ↦ match c with
    | .inl (i,j) => if i = 0 ∧ j = 2 then -inhibition else 0
    | .inr (.inl i) => if i = 2 then 1 else 0
    | .inr (.inr (.inl _)) => 1
    | .inr (.inr (.inr _)) => 1,
    by constructor <;> intros <;> simp [mindActivity, mindTrace]; split_ifs <;> norm_num⟩

/-- The small positive trace contribution is included in the supplied
input unit: all complete transformed supports, including the alternative,
are counted below. -/
def input (load : ℝ) : Fin 3 → ℝ := ![9/10, 9/10, load]

def support (inhibition load : ℝ) : Fin 3 → ℝ :=
  assembledInputs controlMind.drift (input load) (fun _ ↦ 0) (state inhibition).val

theorem support_eq (inhibition load : ℝ) :
    support inhibition load = ![max (1-inhibition) 0, 1, max (load+1/10) 0] := by
  ext i
  fin_cases i <;>
    norm_num [support, assembledInputs, controlMind, RationalMind.toInstance,
      EquationInstance.drift, input, state, data, rawInput,
      mindActivity, mindRelation, mindTrace, mindValue,
      positivePartTransform, oneContentDriftData,
      Fin.sum_univ_succ, sub_eq_add_neg]

def margin (inhibition load : ℝ) : ℝ :=
  support inhibition load 0 - (1/4) * pool controlMind.activity.σ (support inhibition load)

/-- The source's pool-only closing and reversing controls, with the same
semantic ports and the same full entering state. Inhibition is absent, but
the recalled sender is not removed. -/
theorem pool_controls :
    InstanceAdmission controlMind ∧
    0 < margin 0 0 ∧ margin 0 (9/10) = 0 ∧ margin 0 2 < 0 ∧
    mindRelation (state 0).val 0 2 = 0 := by
  refine ⟨admission, ?_, ?_, ?_, by norm_num [state, mindRelation]⟩ <;>
    norm_num [margin, support_eq, pool, controlMind, RationalMind.toInstance, data,
      Fin.sum_univ_succ]

/-- At matched total delay load, direct inhibition lowers the margin by
the stated (1-theta) factor. The semantic annotation has not changed. -/
theorem inhibitory_controls :
    InstanceAdmission controlMind ∧
    support 0 0 2 = support (1/4) 0 2 ∧
    (∀ i, mindActivity (state 0).val i = mindActivity (state (1/4)).val i) ∧
    (∀ i b a, mindValue (state 0).val i b a = mindValue (state (1/4)).val i b a) ∧
    margin (1/4) 0 - margin 0 0 = -(1-1/4)*(1/4) ∧
    margin (1/4) 0 < margin 0 0 := by
  refine ⟨admission, ?_, (fun _ ↦ rfl), (fun _ _ _ ↦ rfl), ?_, ?_⟩ <;>
    norm_num [margin, support_eq, pool, controlMind, RationalMind.toInstance, data,
      Fin.sum_univ_succ]

/-- VN9.5 permits a flat retained confidence scale. A fee display and its
positive sensed input do not imply a strictly rising confidence read. This
is the source's scale control on admitted preparations, not a completed
answer/rating pair on a newly constructed run. -/
theorem flat_scale_control (freeLead feeLead : ℝ) :
    InstanceAdmission controlMind ∧
    (2 : Fin 3) ∈ controlMind.sensed ∧
    input 0 2 < input 2 2 ∧
    Monotone (fun _ : ℝ ↦ (3/4 : ℝ)) ∧
    ¬ ((fun _ : ℝ ↦ (3/4 : ℝ)) freeLead < (fun _ : ℝ ↦ (3/4 : ℝ)) feeLead) := by
  exact ⟨admission, by simp [controlMind, RationalMind.toInstance, data],
    by norm_num [input], monotone_const, lt_irrefl _⟩

end
end MindFormal.Judgment.Preparation
