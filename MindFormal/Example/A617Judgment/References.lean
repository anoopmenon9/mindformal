import MindFormal.Equations.RationalMind
import MindFormal.Run.PhysicalNativeReads
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Judgment.References
noncomputable section
open Set
open scoped NNReal BigOperators

/-- One represented case, all self relations retained, two unequal value
rates, nonconstant positive gain and positive original noise. Only the
compatible coefficient references below are constant; no noisy trajectory or
stationary law is asserted to be constant. -/
def data : RationalMind 1 2 Unit Unit Unit where
  horizons := [()]
  rates := [()]
  ν := 1
  σ := 1
  g := 1/20
  β := 1/2
  η := fun b ↦ (b.val+1)/100
  τ := fun _ ↦ 1
  rate := fun _ ↦ 1
  driveInput := 1
  driveFocus := 1/1000
  residue := fun _ ↦ 0
  presence := fun _ ↦ 1
  delivery := fun _ _ ↦ 0
  response := fun b c ↦ if b=c then 1 else 0
  gainFloor := 1/1000
  gainWeight := fun _ _ ↦ 1/1000
  gainCap := 1
  sensed := Finset.univ
  primary := Finset.univ
  attentionActivity := 1
  attentionValue := fun _ _ ↦ 0
  outputActivity := 1
  outputValue := fun _ _ ↦ 0
  outputs := fun _ ↦ true
  awarenessBar := 0
  attentionBar := 1
  actionBar := 1
  pause := fun _ ↦ 1
  loading := fun c _ ↦ match c with
    | .inr (.inr (.inr _)) => 0
    | _ => 1
  start := fun _ ↦ 0
  schedule := []

theorem admissible : data.Admissible := by
  constructor <;> decide +kernel

abbrev mind := data.toInstance admissible (1/1000000)

theorem admitted : InstanceAdmission mind := data.admission admissible (by norm_num)

def state (x w : ℝ) (hx : 0 ≤ x) : {s : MindState (Fin 1) 2 Unit Unit // PhysicalMindState s} :=
  ⟨Sum.elim (fun _ ↦ w) (Sum.elim (fun _ ↦ x)
    (Sum.elim (fun _ ↦ 0) (fun _ ↦ x))), by
    constructor <;> intros <;> simpa [mindActivity, mindTrace] using hx⟩

abbrev low := state (1/4) (19/42) (by norm_num)
abbrev high := state (1/2) (31/36) (by norm_num)

/-- Both references satisfy every coordinate of I--III and D4 with their
same native zero mode and no eligible focus or action at these activities. -/
theorem balances :
    assembledDrift mind.drift (fun _ ↦ 53/168) 0 low.val = 0 ∧
    assembledDrift mind.drift (fun _ ↦ 19/24) 0 high.val = 0 := by
  constructor <;> ext c <;> rcases c with ij | (i | (ibt | il))
  all_goals
    simp [assembledDrift, EquationInstance.drift, mind, data, RationalMind.toInstance,
      state, low, high, mindActivity, mindTrace, mindRelation, mindValue,
      normalizedTarget, pool, assembledInputs, rawInput, assembledResidual,
      assembledPresenceRate, Fin.sum_univ_succ, positivePartTransform,
      oneContentDriftData] <;> norm_num

/-- The same sole event has frequency one, while both the complete balanced
relation and its fixed-unit activity read differ. This is not a frequency
fit or a claimed acquisition of either reference. -/
theorem different :
    mindRelation low.val 0 0 ≠ mindRelation high.val 0 0 ∧
      mindActivity low.val 0 ≠ mindActivity high.val 0 := by
  norm_num [state, mindRelation, mindActivity]

/-- Both clocks stay unqualified on either deterministic reference, so the
zero focus mode and constant returned input are compatible with IV and V. -/
theorem guards :
    (∀ i, mind.reads.guards true low i < 0 ∧ mind.reads.guards false low i < 0) ∧
    (∀ i, mind.reads.guards true high i < 0 ∧ mind.reads.guards false high i < 0) := by
  constructor <;> intro i <;>
    norm_num [PhysicalNativeReads.guards, physicalReadState, RationalMind.readMap,
      linearRead_apply, mind, data, RationalMind.toInstance,
      low, high, state, mindActivity, mindValue]

/-- Forgetting the teaching amplitude gives the same one-case distribution.
Thus the missing datum is amplitude, already retained in U1--U6, rather
than a difference of case counts. -/
theorem same_case_distribution :
    MeasureTheory.Measure.map (fun _ : Fin 1 → ℝ ↦ ())
      (MeasureTheory.Measure.dirac (fun _ : Fin 1 ↦ (53/168 : ℝ))) =
    MeasureTheory.Measure.map (fun _ : Fin 1 → ℝ ↦ ())
      (MeasureTheory.Measure.dirac (fun _ : Fin 1 ↦ (19/24 : ℝ))) := by
  simp

/-- At admitted physical states, the complete II bracket takes either sign.
Positive gain therefore amplifies writes of either sign. -/
theorem writer_countercases :
    assembledDrift mind.drift 0 0 (state 1 0 (by norm_num)).val (.inl (0,0)) = 1/2000 ∧
    assembledDrift mind.drift 0 0 (state 1 2 (by norm_num)).val (.inl (0,0)) = -3/2000 := by
  have hz : mind.delivery (fun _ ↦ 0) = 0 := admitted.delivery_zero
  norm_num [assembledDrift, mind, data, RationalMind.toInstance, EquationInstance.drift,
    state, mindActivity, mindTrace, mindRelation, mindValue, assembledResidual,
    assembledPresenceRate, Fin.sum_univ_succ, hz]

end
end MindFormal.A617Judgment.References
