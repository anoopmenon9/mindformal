import MindFormal.Example.A617Market.Acquired.ActualPaths
import MindFormal.Run.ReceiptTiming.Native

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A617Market.Acquired
noncomputable section
open Set MeasureTheory MindFormal.ReceiptTiming
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω]

theorem action_score (ε : ℝ) (s : PhysicalState 4 2 Unit Unit) (i : Content) :
    (mind ε).reads.scores false s i=
      mindActivity s.val i+mindValue s.val i 0 ()-mindValue s.val i 1 () := by
  simp [PhysicalNativeReads.scores,physicalReadState,mind,RationalMind.toInstance,
    RationalMind.readMap,linearRead_apply,data,Fin.sum_univ_two]
  ring

theorem focus_score (ε : ℝ) (s : PhysicalState 4 2 Unit Unit) (i : Content) :
    (mind ε).reads.scores true s i=mindActivity s.val i := by
  simp [PhysicalNativeReads.scores,physicalReadState,mind,RationalMind.toInstance,
    RationalMind.readMap,linearRead_apply,data]

theorem action_guard (ε : ℝ) (s : PhysicalState 4 2 Unit Unit) (i : Content) :
    (mind ε).reads.guards false s i=
      if i<2 then mindActivity s.val i+mindValue s.val i 0 ()-
        mindValue s.val i 1 ()+1 else -1 := by
  simp [PhysicalNativeReads.guards,physicalReadState,mind,RationalMind.toInstance,
    RationalMind.readMap,linearRead_apply,data,Fin.sum_univ_two]
  split_ifs <;> ring

theorem focus_guard (ε : ℝ) (s : PhysicalState 4 2 Unit Unit) (i : Content) :
    (mind ε).reads.guards true s i=
      min (mindActivity s.val i-1/5) (mindActivity s.val i-3/10) := by
  simp [PhysicalNativeReads.guards,physicalReadState,mind,RationalMind.toInstance,
    RationalMind.readMap,linearRead_apply,data]

/-- Blank banks and the negative action threshold, with the prescribed
priority, force the first ACTUAL native act to b at zero. -/
theorem actual_first_b (P : Preparation) (arm : Arm) {ε γ : ℝ}
    (hε : 0 < ε) (hγ : 0 < γ) (G : EquationGround Ω Source)
    (hG : CompletedEquationGround G) (ω : Ω) :
    let E := experiment P arm hε hγ G hG
    ((((E.supportHistory ω).native P.H false).search 0).event)=some (0,b) := by
  let E := experiment P arm hε hγ G hG
  let D := E.supportHistory ω
  let S := D.native P.H false
  change (S.search 0).event=some (0,b)
  have hr : S.release 0=0 := S.initial_release
  have hz : D.state 0=0 := experiment_blank P arm hε hγ G hG ω
  have hg (i : Content) : D.reads.guards false (D.realPath 0) i=
      if i<2 then (1:ℝ) else -1 := by
    change (mind ε).reads.guards false (D.realPath 0) i=_
    rw [action_guard]
    change (if i<2 then mindActivity (D.state 0) i+
      mindValue (D.state 0) i 0 ()-mindValue (D.state 0) i 1 ()+1 else -1)=_
    rw [hz]
    simp [mindActivity,mindValue]
  have hs (i : Content) : D.reads.scores false (D.realPath 0) i=0 := by
    change (mind ε).reads.scores false (D.realPath 0) i=_
    rw [action_score]
    change mindActivity (D.state 0) i+mindValue (D.state 0) i 0 ()-
      mindValue (D.state 0) i 1 ()=_
    rw [hz]
    simp [mindActivity,mindValue]
  have he := qualified_release_priority (S.search 0)
    (by rw [hr]; exact P.horizon_positive.le) b
    (by rw [hr,hg]; norm_num [b])
    (by intro j _; rw [hr,hs,hs])
    (by intro j _ _; exact Fin.zero_le _)
  simpa only [hr] using he

end
end MindFormal.A617Market.Acquired
