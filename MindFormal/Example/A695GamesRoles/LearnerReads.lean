import MindFormal.Example.A695GamesRoles.LearnerAdmission
import MindFormal.Run.PhysicalNativeReads
import MindFormal.Run.StateRun

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A695GamesRoles.Learner
noncomputable section
open Set
attribute [local instance] Classical.decEq Classical.propDecidable

theorem action_score (a : Fin 2) (K : ℕ) (epsilon : ℝ) (he : 0 < epsilon)
    (z : State) (hz : PhysicalMindState z) (i : Fin 7) :
    (mind a K epsilon he).reads.scores false (physicalRetract z) i=
      100*mindActivity z i+mindValue z i 0 ()-mindValue z i 1 () := by
  simp only [PhysicalNativeReads.scores,mind,withFunctions,RationalMind.toInstance,
    groupData,data,ContinuousMap.coe_mk,Bool.false_eq_true,ite_false,
    RationalMind.readMap,physicalReadState,linearRead_apply]
  rw [physicalRetract_of_physical hz]
  norm_num [Fin.sum_univ_two]
  ring

theorem action_guard (a : Fin 2) (K : ℕ) (epsilon : ℝ) (he : 0 < epsilon)
    (z : State) (hz : PhysicalMindState z) (i : Fin 7) :
    (mind a K epsilon he).reads.guards false (physicalRetract z) i=
      if i=0 ∨ i=1 then
        100*mindActivity z i+mindValue z i 0 ()-mindValue z i 1 ()-
          (if a=0 then 1/10 else 7) else -1 := by
  have hs := action_score a K epsilon he z hz i
  change (if (mind a K epsilon he).reads.outputs i then
    (mind a K epsilon he).reads.scores false (physicalRetract z) i-
      (mind a K epsilon he).reads.actionBar else -1)=_
  rw [hs]
  by_cases ha : a=0 <;> norm_num [mind,withFunctions,RationalMind.toInstance,groupData,data,ha]

theorem focus_guard (a : Fin 2) (K : ℕ) (epsilon : ℝ) (he : 0 < epsilon)
    (z : State) (hz : PhysicalMindState z) (i : Fin 7) :
    (mind a K epsilon he).reads.guards true (physicalRetract z) i=
      min (mindActivity z i-1/20)
        (mindActivity z i+epsilon^6*(mindValue z i 0 ()-mindValue z i 1 ())-1/20) := by
  simp only [PhysicalNativeReads.guards,mind,withFunctions,RationalMind.toInstance,
    groupData,data,ContinuousMap.coe_mk,ite_true]
  change min (mindActivity (physicalRetract z).val i-(1/20:ℚ))
    (A630GameLearning.Source.attention (epsilon^6)
      (mindActivity (physicalRetract z).val i,mindValue (physicalRetract z).val i)-(1/20:ℚ))=_
  rw [physicalRetract_of_physical hz]
  norm_num [A630GameLearning.Source.attention,A640SharedReports.Source.output]

end
end MindFormal.A695GamesRoles.Learner
