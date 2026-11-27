import MindFormal.Example.A617Transaction.TiltRun
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Transaction.Symmetric
noncomputable section
open Set ContentPermutation
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

theorem qualified_state (ε : ℝ) (s : PhysicalState 3 2 Unit (Fin 2)) :
    0 ≤ (mind ε).reads.guards false s 1 := by
  have ho := (A595Trade.Exclusion.output_bounds (physicalReadState 1 s)).1
  simp only [PhysicalNativeReads.guards,ContinuousMap.coe_mk,Bool.false_eq_true,
    ite_false,mind,RationalMind.toInstance,base,decide_eq_true_eq]
  norm_num at *
  linarith

theorem focus_state (ε : ℝ) (s : PhysicalState 3 2 Unit (Fin 2)) :
    0 ≤ (mind ε).reads.guards true s 0 ∧
      (∀ j, 0 ≤ (mind ε).reads.guards true s j →
        (mind ε).reads.scores true s j ≤ (mind ε).reads.scores true s 0) ∧
      (∀ j, 0 ≤ (mind ε).reads.guards true s j →
        (mind ε).reads.scores true s j=(mind ε).reads.scores true s 0 → (0:Fin 3) ≤ j) := by
  refine ⟨?_,?_,fun j _ _ ↦ Fin.zero_le j⟩
  · simp only [PhysicalNativeReads.guards,ContinuousMap.coe_mk,ite_true,
      mind,RationalMind.toInstance,base]
    simpa using le_min (s.property.1 0) (zero_le_one : (0:ℝ) ≤ 1)
  · intro j _
    simp [PhysicalNativeReads.scores,mind]

variable {H ε : ℝ} (D : PhysicalCouplingData H 3 2 Unit (Fin 2))
  (hg : D.guard=PhysicalNativeReads.guards (Λ := Fin 2) (mind ε).reads)
  (hs : D.score=fun c s ↦ (mind ε).reads.scores c s)
  (hp : ∀ c, D.pause c=1)

include hg hs hp in
/-- Every physical path has exactly the same IV history in this family.
It follows from the native awareness, score and priority checks. -/
theorem focus_history_independent (x y : C(HorizonTime H,PhysicalState 3 2 Unit (Fin 2))) :
    nativeActionHistory (D.observe x true)=nativeActionHistory (D.observe y true) := by
  have hw (z : C(HorizonTime H,PhysicalState 3 2 Unit (Fin 2))) :
      ∀ t : ℝ, 0 ≤ t → 0 ≤ D.guard true (z.IccExtend D.horizon_nonneg t) 0 ∧
        (∀ j, 0 ≤ D.guard true (z.IccExtend D.horizon_nonneg t) j →
          D.score true (z.IccExtend D.horizon_nonneg t) j ≤ D.score true (z.IccExtend D.horizon_nonneg t) 0) ∧
        (∀ j, 0 ≤ D.guard true (z.IccExtend D.horizon_nonneg t) j →
          D.score true (z.IccExtend D.horizon_nonneg t) j=D.score true (z.IccExtend D.horizon_nonneg t) 0 →
          (0:Fin 3) ≤ j) := by
    intro t _
    rw [hg,hs]
    exact focus_state ε _
  apply Subtype.ext
  funext k
  by_cases hk : (k:ℝ) ≤ H
  · have hx := (release_calendar (D.observe x true) (hp true) 0 (hw x) k hk).2
    have hy := (release_calendar (D.observe y true) (hp true) 0 (hw y) k hk).2
    simp [nativeActionHistory,hx,hy]
  · have hx := calendar_absent (D.observe x true) (hp true) (lt_of_not_ge hk)
    have hy := calendar_absent (D.observe y true) (hp true) (lt_of_not_ge hk)
    simp [nativeActionHistory,hx,hy]

include hg hp in
/-- V labels may change, but their actual strict-past count is unchanged. -/
theorem action_count_independent (x y : C(HorizonTime H,PhysicalState 3 2 Unit (Fin 2))) (t : ℝ) :
    RetainedClock.nextIndex (actionPast t (nativeActionHistory (D.observe x false)))=
      RetainedClock.nextIndex (actionPast t (nativeActionHistory (D.observe y false))) := by
  apply calendar_count (D.observe x false) (D.observe y false) (hp false) (hp false)
  all_goals intro u _; refine ⟨1,?_⟩; rw [hg]; exact qualified_state ε _

include hg hs hp in
/-- The value tilt's own IV/V records imply its own input and pulse.
No agreement of two desired native histories is assumed. -/
theorem tilted_native (hd : D.data=(mind ε).drift)
    (z : C(HorizonTime H,ℝ))
    (hSym : ∀ t, state swap (D.response D.coupledHistory t)=D.response D.coupledHistory t)
    (hworld : ∀ t h h', RetainedClock.nextIndex (actionPast t h)=RetainedClock.nextIndex (actionPast t h') →
      D.world.read t (actionPast t h)=D.world.read t (actionPast t h')) :
    (tiltedData D z).coupledPath=tiltedPath D z := by
  let x := tiltedPath D z
  let y := D.coupledPath
  have hy (c : Bool) : (D.coupledHistory c).val=nativeActionHistory (D.observe y c) :=
    (physical_coupled_solution D).2 c
  have ho (c : Bool) : (tiltedData D z).observe x c=D.observe x c := rfl
  have hq : historyPulse ((tiltedData D z).pause true) (tiltedHistory D z true).val=
      historyPulse (D.pause true) (D.coupledHistory true).val := by
    rw [hy true]
    change historyPulse (D.pause true) (nativeActionHistory (D.observe x true))=_
    rw [focus_history_independent D hg hs hp x y]
  have hu : ∀ t ∈ Icc 0 H, (tiltedData D z).world.input (tiltedHistory D z false).val t=
      D.world.input (D.coupledHistory false).val t := by
    intro t _
    rw [hy false]
    change D.world.read (max t 0) (actionPast (max t 0) (nativeActionHistory (D.observe x false)))=
      D.world.read (max t 0) (actionPast (max t 0) (nativeActionHistory (D.observe y false)))
    apply hworld
    exact action_count_independent D hg hp x y _
  have hf := tilted_fixed D hd z hSym hu hq
  have hx : PhysicalCoupledSolution (tiltedData D z) x (tiltedHistory D z) :=
    ⟨hf,fun _ ↦ rfl⟩
  exact ((physical_coupled_unique (tiltedData D z) x (tiltedHistory D z) hx).2).symm

end
end MindFormal.A617Transaction.Symmetric
