import MindFormal.Example.ReceptionExtension.Mind
import MindFormal.Run.PhysicalCoupledUniqueness

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceptionExtension
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- Both complete writers, every activity and D4 agree on the old range.
No pathwise state bound or event/calendar agreement is a premise. -/
theorem drift_old (γ ε h : ℝ) (u q : Fin 2 → ℝ) (s : MindState (Fin 2) 2 Unit Unit)
    (hu : ∀ i, u i ≤ 2) :
    assembledDrift (mind γ ε h).drift u q s=assembledDrift (mind 0 ε h).drift u q s := by
  have hd (i) : (mind γ ε h).drift.drive (u i) (q i) (mindValue s i)=
      (mind 0 ε h).drift.drive (u i) (q i) (mindValue s i) := drive_old γ _ _ _ (hu i)
  have hi : assembledInputs (mind γ ε h).drift u q s=
      assembledInputs (mind 0 ε h).drift u q s := by
    unfold assembledInputs
    simp only [hd]
    rfl
  funext c
  rcases c with ij | (i | (iba | il))
  · simp only [assembledDrift,Sum.elim_inl,hd]
    rfl
  · simp only [assembledDrift,Sum.elim_inr,Sum.elim_inl,hi]
    rfl
  · rfl
  · rfl

/-- The existing coupled solution is transported using field agreement
on the permitted received inputs. Native histories are conclusions of the
upstream uniqueness theorem, not supplied equality assumptions. -/
theorem coupled_eq {H : ℝ} (D D' : PhysicalCouplingData H 2 2 Unit Unit)
    (hs : D.start=D'.start) (hd : D.driver=D'.driver)
    (hp : D.pause=D'.pause) (hg : D.guard=D'.guard) (ho : D.score=D'.score)
    (he : ∀ h : ClockHistories 2, ∀ t ∈ Icc (0:ℝ) H, ∀ s,
      assembledDrift D.data (D.world.input (h false).val t)
        (historyPulse (D.pause true) (h true).val t) s=
      assembledDrift D'.data (D'.world.input (h false).val t)
        (historyPulse (D'.pause true) (h true).val t) s) :
    D.coupledHistory=D'.coupledHistory ∧ D.coupledPath=D'.coupledPath := by
  let x := D.coupledPath
  let hist := D.coupledHistory
  have hx := physical_coupled_solution D
  apply physical_coupled_unique D' x hist
  refine ⟨?_,?_⟩
  · obtain ⟨hx0,hphys,hi,hfix⟩ := hx.1
    have heq : EqOn
        (fun t ↦ assembledDrift D.data (D.world.input (hist false).val t)
          (historyPulse (D.pause true) (hist true).val t)
          ((physicalPathValue x).IccExtend D.horizon_nonneg t))
        (fun t ↦ assembledDrift D'.data (D'.world.input (hist false).val t)
          (historyPulse (D'.pause true) (hist true).val t)
          ((physicalPathValue x).IccExtend D'.horizon_nonneg t)) (Icc 0 H) := by
      intro t ht
      exact he hist t ht _
    have hi' := hi.congr (fun t ht ↦ heq (by
      rw [uIoc_of_le D.horizon_nonneg] at ht; exact ⟨ht.1.le,ht.2⟩))
    refine ⟨by simpa only [←hs] using hx0,hphys,hi',?_⟩
    have hf := reflectedForcing_congr_on D.horizon_nonneg mindFloor _ _ hi hi'
      D.start.val D.driver heq
    rw [hs,hd] at hf
    exact hf.symm.trans (by simpa only [←hs,←hd] using hfix)
  · intro c
    have heq : nativeActionHistory (D.observe x c)=nativeActionHistory (D'.observe x c) := by
      cases D
      cases D'
      cases hp
      cases hg
      cases ho
      rfl
    exact (hx.2 c).trans heq

end
end MindFormal.ReceptionExtension
