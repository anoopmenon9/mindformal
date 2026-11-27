import MindFormal.Example.A678PracticeCounters.Support
import MindFormal.Run.A595Carried.ReleaseLattice

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A678PracticeCounters
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open CountableContinuationRepair
open scoped NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Unit → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {k : Fin 3} {r : Native k hB} {L : r.Regulator} {ω : Ω}

abbrev actual (L : r.Regulator) := (complete L).observed
abbrev schedule (L : r.Regulator) (ω : Ω) := (actual L).nativeSchedule (5 / 2) ω () false

namespace Certified
variable (Q : Certified L ω)

theorem score_eq {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (5 / 2)) (i : Fin 2) :
    (actual L).nativeScore (5 / 2) ω () false t i =
      mindActivity (Q.realization.path.state t) i +
        (if k = 0 then -mindValue (Q.realization.path.state t) i 0 () else 0) := by
  unfold ObservedContinuation.nativeScore
  rw [ContinuousMap.coe_IccExtend,Set.IccExtend_of_mem _ _ ht]
  rw [Q.realization.state]
  have hn := (Q.realization.path.physical t).1 i
  rw [Q.realization.state] at hn
  fin_cases k <;>
    norm_num [actual,complete,A617Judgment.PreparedNative.complete,
      PrimitiveGroup.NativeContinuation.Regulator.observed,primitive,
      mind,RationalMind.toInstance,data,PhysicalNativeReads.scores,
      physicalReadState,linearRead_apply,RationalMind.readMap,mindActivity,mindValue,
      physicalRetract,retractPath,processPath] <;>
    exact hn

theorem guard_eq {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (5 / 2)) (i : Fin 2) :
    (actual L).nativeGuard (5 / 2) ω () false t i =
      if k = 2 ∧ i ≠ 0 then -1
      else (actual L).nativeScore (5 / 2) ω () false t i - (data k).actionBar := by
  unfold ObservedContinuation.nativeGuard ObservedContinuation.nativeScore
  rw [ContinuousMap.coe_IccExtend,Set.IccExtend_of_mem _ _ ht]
  fin_cases k <;> fin_cases i <;>
    norm_num [actual,complete,A617Judgment.PreparedNative.complete,
      PrimitiveGroup.NativeContinuation.Regulator.observed,primitive,
      mind,RationalMind.toInstance,data,PhysicalNativeReads.guards,
      PhysicalNativeReads.scores]

theorem pause_eq : ((actual L).member ()).pause false = 1 := by
  norm_num [actual,complete,A617Judgment.PreparedNative.complete,
    PrimitiveGroup.NativeContinuation.Regulator.observed,primitive,
    mind,RationalMind.toInstance,data]

theorem release_zero : (schedule L ω).release 0 = 0 := (schedule L ω).initial_release

end Certified
end
end MindFormal.A678PracticeCounters
