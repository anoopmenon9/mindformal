import MindFormal.Example.A617Transaction.Tilt
import MindFormal.Run.ResidualClockIdentity
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Transaction.Symmetric
noncomputable section
open Set
attribute [local instance] Classical.decEq Classical.propDecidable

/-- A perpetually qualified menu has its actual release calendar even
when its native winning label changes. -/
theorem qualified_calendar {N : ℕ} {g f : ℝ → Fin N → ℝ} {H pause : ℝ}
    (S : NativeSchedule g f H pause) (hpause : pause=1) (hq : ∀ t, 0 ≤ t → ∃ i, 0 ≤ g t i) :
    ∀ k : ℕ, (k : ℝ) ≤ H → S.release k=k ∧ ∃ i, (S.search k).event=some ((k:ℝ),i) := by
  intro k
  induction k with
  | zero =>
    intro hk
    have hr := S.initial_release
    obtain ⟨i,hi⟩ := hq 0 le_rfl
    obtain ⟨t,j,he,ht⟩ := native_qualified_by (S.search 0) (by simpa [hr] using And.intro (le_refl (0:ℝ)) hk) i hi
    have htr : t=0 := le_antisymm ht (by simpa [hr] using ((S.search 0).attained t j he).1)
    exact ⟨by simpa using hr,j,by simpa [htr] using he⟩
  | succ k ih =>
    intro hk
    obtain ⟨hr,i,he⟩ := ih (le_trans (by exact_mod_cast Nat.le_succ k) hk)
    have hr' : S.release (k+1)=(k+1:ℕ) := by rw [S.next_release k k i he,hpause]; simp
    obtain ⟨j,hj⟩ := hq (k+1:ℕ) (Nat.cast_nonneg _)
    obtain ⟨t,l,he',ht⟩ := native_qualified_by (S.search (k+1)) (by rw [hr']; exact ⟨le_rfl,hk⟩) j hj
    have ht' : t=(k+1:ℕ) := le_antisymm ht (by simpa [hr'] using ((S.search (k+1)).attained t l he').1)
    exact ⟨hr',l,by simpa [ht'] using he'⟩

theorem calendar_absent {N : ℕ} {g f : ℝ → Fin N → ℝ} {H pause : ℝ}
    (S : NativeSchedule g f H pause) (hpause : pause=1) {k : ℕ} (hk : H < k) : (S.search k).event=none := by
  cases he : (S.search k).event with
  | none => rfl
  | some p =>
    have hlo := native_event_time_lower S k p.1 p.2 he
    have hhi := ((S.search k).attained p.1 p.2 he).2.1
    simp only [hpause,mul_one] at hlo
    exact False.elim (not_le_of_gt hk (hlo.trans hhi))

/-- The strict-past returned-input selector sees the actual count, independent
of which qualified Q label won. Exact event times, including t itself, are retained. -/
theorem calendar_count {N : ℕ} {g f g' f' : ℝ → Fin N → ℝ} {H pause pause' : ℝ}
    (S : NativeSchedule g f H pause) (S' : NativeSchedule g' f' H pause')
    (hpause : pause=1) (hpause' : pause'=1)
    (hq : ∀ t, 0 ≤ t → ∃ i, 0 ≤ g t i)
    (hq' : ∀ t, 0 ≤ t → ∃ i, 0 ≤ g' t i) (t : ℝ) :
    RetainedClock.nextIndex (actionPast t (nativeActionHistory S))=
      RetainedClock.nextIndex (actionPast t (nativeActionHistory S')) := by
  have hpq (k : ℕ) : ((actionPast t (nativeActionHistory S)).val k).2=Sum.inr () ↔
      ((actionPast t (nativeActionHistory S')).val k).2=Sum.inr () := by
    by_cases hk : (k:ℝ) ≤ H
    · obtain ⟨_,i,hi⟩ := qualified_calendar S hpause hq k hk
      obtain ⟨_,j,hj⟩ := qualified_calendar S' hpause' hq' k hk
      by_cases ht : (k:ℝ) < t <;> simp [actionPast,nativeActionHistory,hi,hj,emptyActionSlot,ht]
    · have hi := calendar_absent S hpause (lt_of_not_ge hk)
      have hj := calendar_absent S' hpause' (lt_of_not_ge hk)
      simp [actionPast,nativeActionHistory,hi,hj,emptyActionSlot]
  unfold RetainedClock.nextIndex
  have hfind (p q : ℕ → Prop) (dp : DecidablePred p) (dq : DecidablePred q)
      (hp : ∃ k, p k) (hq : ∃ k, q k) (he : ∀ k, p k ↔ q k) :
      @Nat.find p dp hp = @Nat.find q dq hq := by
    have heq : p=q := funext fun k ↦ propext (he k)
    subst q
    have hd : dp=dq := Subsingleton.elim _ _
    subst dq
    rfl
  exact hfind _ _ _ _ _ _ hpq

end
end MindFormal.A617Transaction.Symmetric
