import MindFormal.Equations.NativeComparison
import MindFormal.Equations.NativeRecursion

set_option linter.style.header false

namespace MindFormal.A876HistoryRepair
noncomputable section
open Set

/-- Native selection depends on the qualification set and ranking,
including priority and deferral. Guard values below threshold need not
coincide. No winning history is assumed in this transport. -/
theorem native_search_qualification_eq {N : ℕ}
    {g g' f : ℝ → Fin N → ℝ} {r r' H : ℝ}
    (S : NativeSearch g f r H) (T : NativeSearch g' f r' H)
    (hr : r = r') (hg : ∀ t i, 0 ≤ g t i ↔ 0 ≤ g' t i) :
    S.event = T.event := by
  subst r'
  cases hs : S.event with
  | none =>
    apply Eq.symm
    apply (native_none_iff T).mpr
    intro t ht i
    exact lt_of_not_ge (fun h ↦ (not_lt_of_ge ((hg t i).mpr h)) (S.deferred hs t ht i))
  | some p =>
    obtain ⟨hrt,htH,hq,hb,hm,hp⟩ := (native_event_iff S p.2).mp hs
    apply Eq.symm
    apply (native_event_iff T p.2).mpr
    refine ⟨hrt,htH,(hg _ _).mp hq,?_,?_,?_⟩
    · intro s hrs hst j
      exact lt_of_not_ge (fun h ↦ (not_lt_of_ge ((hg s j).mpr h)) (hb s hrs hst j))
    · intro j hj
      exact hm j ((hg _ _).mpr hj)
    · intro j hj hf
      exact hp j ((hg _ _).mpr hj) hf

/-- Both endogenous schedules agree when their qualification sets and
ranking agree and their actual pauses coincide. Release equality is derived
from previous own events; it is not a supplied clock sequence. -/
theorem native_schedule_qualification_eq {N : ℕ}
    {g g' f : ℝ → Fin N → ℝ} {H p : ℝ}
    (S : NativeSchedule g f H p) (T : NativeSchedule g' f H p)
    (hg : ∀ t i, 0 ≤ g t i ↔ 0 ≤ g' t i) :
    ∀ k, (S.search k).event = (T.search k).event := by
  intro k
  induction k with
  | zero =>
    exact native_search_qualification_eq _ _
      (S.initial_release.trans T.initial_release.symm) hg
  | succ k ih =>
    cases hs : (S.search k).event with
    | none =>
      have ht := ih.symm.trans hs
      rw [S.terminal k hs,T.terminal k ht]
    | some e =>
      have ht := ih.symm.trans hs
      exact native_search_qualification_eq _ _
        ((S.next_release k e.1 e.2 hs).trans (T.next_release k e.1 e.2 ht).symm) hg

theorem native_schedule_qualification_compare {N : ℕ}
    {g g' f f' : ℝ → Fin N → ℝ} {H p p' : ℝ}
    (S : NativeSchedule g f H p) (T : NativeSchedule g' f' H p')
    (hf : f = f') (hp : p = p') (hg : ∀ t i, 0 ≤ g t i ↔ 0 ≤ g' t i) :
    ∀ k, (S.search k).event = (T.search k).event := by
  subst f' p'
  exact native_schedule_qualification_eq S T hg

end
end MindFormal.A876HistoryRepair
