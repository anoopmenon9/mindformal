import MindFormal.Equations.RationalMind
import MindFormal.Run.PhysicalNativeReads
set_option linter.style.header false

namespace MindFormal.Capture
noncomputable section
open Set
open scoped BigOperators

/-- An active admitted instance for §2's flat-value read comparison.
Two value kinds have unequal positive learning rates. Presence, primary
delivery and both read/activity coefficients are positive, gain responds
to surprise, both native masks are available, and all required noise is
nonzero. Only the explicitly permitted value sensitivity of Y and O is flat. -/
def flatReadData : RationalMind 2 2 Unit Unit Unit where
  horizons := [()]
  rates := [()]
  ν := 1
  σ := 1
  g := 1/10
  β := 1/2
  η := ![1,2]
  τ := fun _ ↦ 1
  rate := fun _ ↦ 1
  driveInput := 1
  driveFocus := 1
  residue := fun _ ↦ 1/10
  presence := fun _ ↦ 1
  delivery := fun _ _ ↦ 1
  response := fun b c ↦ if b = c then 1 else 0
  gainFloor := 1
  gainWeight := fun _ _ ↦ 1/10
  gainCap := 1
  sensed := Finset.univ
  primary := {0}
  attentionActivity := 1
  attentionValue := fun _ _ ↦ 0
  outputActivity := 1
  outputValue := fun _ _ ↦ 0
  outputs := fun _ ↦ true
  awarenessBar := 1/20
  attentionBar := 1/20
  actionBar := 1/20
  pause := fun _ ↦ 1
  loading := fun c _ ↦ match c with
    | .inr (.inr (.inr _)) => 0
    | _ => 1
  start := fun _ ↦ 0
  schedule := []

theorem flatReadData_admissible : flatReadData.Admissible := by
  constructor <;> norm_num [flatReadData, Fin.forall_fin_succ]

/-- Both preparations are complete physical states, with equal positive
activities/traces and relation banks. The first appetitive coordinate at
content zero is raised from zero to one, with no other value change. -/
def flatReadState (value : ℝ) : PhysicalState 2 2 Unit Unit :=
  ⟨fun c ↦ match c with
    | .inl _ => 1/4
    | .inr (.inl _) => 1
    | .inr (.inr (.inl (i,b,_))) => if i = 0 ∧ b = 0 then value else 0
    | .inr (.inr (.inr _)) => 1,
    by constructor <;> intros <;> norm_num [mindActivity,mindTrace]⟩

/-- A positive appetitive increment with unchanged qualified native
attention/action scores. This is the proof's readout-level nonimplication,
proved on two admitted preparations, with no held noisy trajectory. -/
theorem appetitive_increment_flat_scores :
    let I := flatReadData.toInstance flatReadData_admissible 1
    InstanceAdmission I ∧
    0 < mindValue (flatReadState 1).val 0 0 () -
      mindValue (flatReadState 0).val 0 0 () ∧
    I.reads.attention (physicalReadState 0 (flatReadState 1)) =
      I.reads.attention (physicalReadState 0 (flatReadState 0)) ∧
    I.reads.output (physicalReadState 0 (flatReadState 1)) =
      I.reads.output (physicalReadState 0 (flatReadState 0)) ∧
    I.reads.awarenessBar < mindActivity (flatReadState 0).val 0 ∧
    I.reads.attentionBar < I.reads.attention (physicalReadState 0 (flatReadState 0)) ∧
    I.reads.actionBar < I.reads.output (physicalReadState 0 (flatReadState 0)) ∧
    I.η 0 ≠ I.η 1 ∧ I.gain 0 < I.gain (fun _ _ ↦ 1) := by
  refine ⟨RationalMind.admission _ flatReadData_admissible zero_lt_one, ?_⟩
  norm_num [flatReadData,RationalMind.toInstance,RationalMind.readMap,
    linearRead_apply,physicalReadState,flatReadState,mindValue,mindActivity,
    Fin.sum_univ_succ]
end
end MindFormal.Capture
