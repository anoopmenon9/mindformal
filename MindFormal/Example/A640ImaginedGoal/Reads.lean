import MindFormal.Example.A640ImaginedGoal.World
import MindFormal.Example.A640ImaginedGoal.Continuity
import MindFormal.Run.A640ImaginedGoal.Native
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640ImaginedGoal
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open CountableContinuationRepair
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

def actualOutput (access : Bool) (s : State) (i : Fin 3) : ℝ :=
  if access then mindActivity s i + (Real.tanh (mindValue s i 0 ()) -
    Real.tanh (mindValue s i 1 ())) / 10 else outputScore s i

theorem attention_eq (access : Bool) (ε strength h : ℝ)
    (s : PhysicalState 3 2 Unit Unit) (i : Fin 3) :
    (mind access ε strength h).reads.attention (physicalReadState i s) =
      attentionScore access s.val i := by
  cases access <;> rfl

theorem output_eq (access : Bool) (ε strength h : ℝ)
    (s : PhysicalState 3 2 Unit Unit) (i : Fin 3) :
    (mind access ε strength h).reads.output (physicalReadState i s) =
      actualOutput access s.val i := by
  cases access
  · norm_num [mind, baseMind, withDrive, A595Carried.Source.withGain,
      A595Carried.Source.withAttention, data, A595Carried.Nonidentification.data,
      RationalMind.toInstance, RationalMind.readMap, linearRead_apply,
      physicalReadState, actualOutput, outputScore, Fin.sum_univ_succ]
    ring
  · norm_num [mind, baseMind, A595Carried.Source.withOutput,
      PageFamily.score, physicalReadState, actualOutput]
    ring

theorem focus_guard_eq (access : Bool) (ε strength h : ℝ)
    (s : PhysicalState 3 2 Unit Unit) (i : Fin 3) :
    (mind access ε strength h).reads.guards true s i =
      min (mindActivity s.val i - (if access then 1 / 10 else 3 / 10))
        (attentionScore access s.val i - (if access then 2 / 5 else 7 / 20)) := by
  change min _ (_ - _) = _
  rw [attention_eq]
  cases access <;> norm_num [mind, baseMind, withDrive,
    A595Carried.Source.withGain, A595Carried.Source.withAttention,
    A595Carried.Source.withOutput, data, RationalMind.toInstance]

theorem action_guard_eq (access : Bool) (ε strength h : ℝ)
    (s : PhysicalState 3 2 Unit Unit) (i : Fin 3) :
    (mind access ε strength h).reads.guards false s i =
      if i = outputIndex access then actualOutput access s.val i -
        (if access then 2 / 5 else 3 / 20 + h / 30) else -1 := by
  simp only [PhysicalNativeReads.guards, ContinuousMap.coe_mk,
    Bool.false_eq_true, ite_false, output_eq]
  have hm : (mind access ε strength h).reads.outputs i = decide (i = outputIndex access) := by
    cases access <;> rfl
  rw [hm]
  have hbar : (mind access ε strength h).reads.actionBar =
      if access then 2 / 5 else 3 / 20 + h / 30 := rfl
  rw [hbar]
  by_cases hi : i = outputIndex access <;> simp [hi]

theorem returned_before (access : Bool) (hist : FiniteActionHistory (Fin 3))
    {a t : ℝ} (he : hist.val 0 = (a, Sum.inl (outputIndex access))) (ht : t ≤ a) :
    returned access (actionPast t hist) = before access := by
  simp [returned, actionPast, he, not_lt_of_ge ht, emptyActionSlot]

theorem returned_after (access : Bool) (hist : FiniteActionHistory (Fin 3))
    {a t : ℝ} (he : hist.val 0 = (a, Sum.inl (outputIndex access))) (ht : a < t) :
    returned access (actionPast t hist) = after access := by
  simp [returned, actionPast, he, ht]

theorem returned_none (access : Bool) (hist : FiniteActionHistory (Fin 3))
    (he : hist.val 0 = emptyActionSlot (Fin 3)) (t : ℝ) :
    returned access (actionPast t hist) = before access := by
  simp [returned, actionPast, he, emptyActionSlot]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Coord → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {access : Bool} {ε strength h : ℝ} {hε : 0 < ε} {hs : 0 < strength}
  {hh : 0 < h} {hh1 : h ≤ 1} {r : Native access hε hs hh hh1 hB}

theorem native_input (L : r.Regulator) (H : ℝ≥0) (ω : Ω)
    {t : ℝ≥0} (ht : t ≤ H) :
    (complete L).observed.input t ω () = returned access
      (actionPast t ((complete L).observed.records H ω () false).val) := by
  change r.rawInput t ω () = _
  rw [r.rawInput_horizon ht ω]
  rfl

theorem native_mode (L : r.Regulator) (H : ℝ≥0) (ω : Ω)
    {t : ℝ≥0} (ht : t ≤ H) :
    (complete L).observed.rawMode t ω () =
      nativeFocusPulse ((complete L).observed.nativeSchedule H ω () true) t := by
  change r.rawMode t ω () = _
  rw [r.rawMode_horizon ht ω]
  change residualPulse (fun _ ↦ 0) ((mind access ε strength h).pause true)
    ((complete L).observed.records H ω () true).val t = _
  rw [← historyPulse_native]
  funext i
  change max (if (t : ℝ) < 0 then 1 else 0) _ = _
  rw [ite_eq_right (not_lt_of_ge t.coe_nonneg)]
  exact max_eq_right (by unfold historyPulse; split_ifs <;> norm_num)

theorem native_focus_guard (L : r.Regulator) (H : ℝ≥0) (ω : Ω)
    (R : SharpRealization (complete L) () ω) {t : ℝ} (ht : t ∈ Icc 0 (H : ℝ))
    (i : Fin 3) :
    (complete L).observed.nativeGuard H ω () true t i =
      min (mindActivity (R.path.state t) i - (if access then 1 / 10 else 3 / 10))
        (attentionScore access (R.path.state t) i - (if access then 2 / 5 else 7 / 20)) := by
  have hp : PhysicalMindState ((complete L).observed.path () t.toNNReal ω) := by
    rw [← R.state]
    exact R.path.physical t
  unfold ObservedContinuation.nativeGuard
  change (mind access ε strength h).reads.guards true _ i = _
  rw [focus_guard_eq, native_path_physical _ H ω () ht hp, ← R.state]

theorem native_action_guard (L : r.Regulator) (H : ℝ≥0) (ω : Ω)
    (R : SharpRealization (complete L) () ω) {t : ℝ} (ht : t ∈ Icc 0 (H : ℝ))
    (i : Fin 3) :
    (complete L).observed.nativeGuard H ω () false t i =
      if i = outputIndex access then actualOutput access (R.path.state t) i -
        (if access then 2 / 5 else 3 / 20 + h / 30) else -1 := by
  have hp : PhysicalMindState ((complete L).observed.path () t.toNNReal ω) := by
    rw [← R.state]
    exact R.path.physical t
  unfold ObservedContinuation.nativeGuard
  change (mind access ε strength h).reads.guards false _ i = _
  rw [action_guard_eq, native_path_physical _ H ω () ht hp, ← R.state]

theorem native_focus_score (L : r.Regulator) (H : ℝ≥0) (ω : Ω)
    (R : SharpRealization (complete L) () ω) {t : ℝ} (ht : t ∈ Icc 0 (H : ℝ))
    (i : Fin 3) :
    (complete L).observed.nativeScore H ω () true t i =
      attentionScore access (R.path.state t) i := by
  have hp : PhysicalMindState ((complete L).observed.path () t.toNNReal ω) := by
    rw [← R.state]
    exact R.path.physical t
  unfold ObservedContinuation.nativeScore
  change (mind access ε strength h).reads.attention (physicalReadState i _) = _
  rw [attention_eq, native_path_physical _ H ω () ht hp, ← R.state]

end
end MindFormal.A640ImaginedGoal
