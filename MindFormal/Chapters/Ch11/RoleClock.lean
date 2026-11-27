import MindFormal.Chapters.Ch11.RoleBlank
import MindFormal.Equations.NativeComparison
import MindFormal.Equations.NativeRecursion
set_option linter.style.header false

/-! Native readiness and first acts after the ready blank, without resetting a clock. -/
namespace MindFormal
noncomputable section
open Set

/-- The first original slot whose event has not preceded a given cut.
The finite native index bound supplies existence even if there is no event. -/
theorem native_first_slot {N : ℕ} {g f : ℝ → Fin N → ℝ} {H p a : ℝ}
    (S : NativeSchedule g f H p) :
    ∃ n, (∀ m < n, ∃ t i, (S.search m).event = some (t,i) ∧ t < a) ∧
      (∀ t i, (S.search n).event = some (t,i) → a ≤ t) := by
  classical
  let P := fun n ↦ ∀ t i, (S.search n).event = some (t,i) → a ≤ t
  have hex : ∃ n, P n := by
    refine ⟨⌊H/p⌋₊+1, ?_⟩
    intro t i he
    have hc := native_event_index_cap S he
    omega
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  intro m hm
  have hp : ¬ P m := Nat.find_min hex hm
  dsimp only [P] at hp
  push Not at hp
  exact hp

/-- A blank that excludes qualification for one whole pause leaves an
original search released by a. All its preceding events are before a. -/
theorem native_ready_slot {N : ℕ} {g f : ℝ → Fin N → ℝ} {H p a : ℝ}
    (S : NativeSchedule g f H p) (ha : 0 ≤ a)
    (hblank : ∀ t ∈ Icc (a - p) a, ∀ i, g t i < 0) :
    ∃ n, S.release n ≤ a ∧
      (∀ m < n, ∃ t i, (S.search m).event = some (t,i) ∧ t < a) ∧
      (∀ t i, (S.search n).event = some (t,i) → a ≤ t) := by
  obtain ⟨n,hbefore,hn⟩ := native_first_slot (a := a) S
  refine ⟨n, ?_, hbefore, hn⟩
  cases he : n with
  | zero => simpa only [he, S.initial_release] using ha
  | succ m =>
    obtain ⟨t,i,hit,hta⟩ := hbefore m (by omega)
    have htp : t < a-p := by
      by_contra h
      exact (not_lt_of_ge ((S.search m).attained t i hit).2.2)
        (hblank t ⟨le_of_not_gt h, hta.le⟩ i)
    rw [S.next_release m t i hit]
    linarith

/-- Sustained qualification forces a native event after at most one
pause, even when the incoming clock has an arbitrary earlier history. -/
theorem native_in_plateau {N : ℕ} {g f : ℝ → Fin N → ℝ} {H p a d : ℝ}
    (S : NativeSchedule g f H p) (ha : 0 ≤ a) (had : a + p ≤ d) (hdH : d ≤ H)
    (i : Fin N) (hq : 0 ≤ g d i) :
    ∃ n t j, t ∈ Icc a d ∧ (S.search n).event = some (t,j) := by
  obtain ⟨n,hbefore,hn⟩ := native_first_slot (a := a) S
  have hr : S.release n ≤ a + p := by
    cases he : n with
    | zero => rw [S.initial_release]; linarith [S.positive_pause]
    | succ m =>
      obtain ⟨t,j,hj,ht⟩ := hbefore m (by omega)
      rw [S.next_release m t j hj]
      linarith
  obtain ⟨t,j,hj,ht⟩ := native_qualified_by (S.search n) ⟨hr.trans had,hdH⟩ i hq
  exact ⟨n,t,j,⟨hn t j hj,ht⟩,hj⟩

/-- If every guard is negative up to the first potential event, then
there is no event on the interval. The prefix premise permits strict-past
feedback; it is not a supplied native event or an input frozen after one. -/
theorem native_no_event_prefix {N : ℕ} {g f : ℝ → Fin N → ℝ} {H p a d : ℝ}
    (S : NativeSchedule g f H p)
    (hread : ∀ t ∈ Icc a d,
      (∀ n s i, (S.search n).event = some (s, i) → a ≤ s → t ≤ s) →
      ∀ i, g t i < 0) :
    ∀ n t i, t ∈ Icc a d → (S.search n).event ≠ some (t,i) := by
  classical
  intro m u j hu hm
  let P := fun n ↦ ∃ t i, t ∈ Icc a d ∧ (S.search n).event = some (t,i)
  have hex : ∃ n, P n := ⟨m,u,j,hu,hm⟩
  let n := Nat.find hex
  obtain ⟨t,i,ht,hi⟩ := Nat.find_spec hex
  have hfirst : ∀ m s j, (S.search m).event = some (s,j) → a ≤ s → t ≤ s := by
    intro m s j hm hs
    rcases lt_trichotomy m n with h | h | h
    · have hst := native_event_separated S h hm hi
      have hsd : s ≤ d := by linarith [S.positive_pause,ht.2]
      exact False.elim (Nat.find_min hex h ⟨s,j,⟨hs,hsd⟩,hm⟩)
    · subst m
      have he := Option.some.inj (hi.symm.trans hm)
      cases he
      exact le_rfl
    · have hst := native_event_separated S h hi hm
      linarith [S.positive_pause]
  exact (not_lt_of_ge ((S.search n).attained t i hi).2.2) (hread t ht hfirst i)

/-- A ready blank and prefix score estimates force the first following
native event. Score estimates are required only until that event; changing
the input strictly after it therefore needs no artificial held-input law. -/
theorem native_first_after_blank {N : ℕ} {g f : ℝ → Fin N → ℝ} {H p a d : ℝ}
    (S : NativeSchedule g f H p) (ha : 0 ≤ a) (had : a ≤ d) (hdH : d ≤ H)
    (hblank : ∀ t ∈ Icc (a - p) a, ∀ i, g t i < 0) (right : Fin N)
    (hread : ∀ t ∈ Icc a d,
      (∀ n s i, (S.search n).event = some (s, i) → a ≤ s → t ≤ s) →
      (∀ i, i ≠ right → g t i < 0) ∧ (t = d → 0 ≤ g t right)) :
    ∃ n t, t ∈ Icc a d ∧ (S.search n).event = some (t,right) ∧
      ∀ m s i, (S.search m).event = some (s,i) → a ≤ s → t ≤ s := by
  obtain ⟨n, hrelease, hbefore, hafter⟩ := native_ready_slot S ha hblank
  have hprefix {t : ℝ} (ha' : a ≤ t)
      (hslot : ∀ s i, (S.search n).event = some (s,i) → t ≤ s) :
      ∀ m s i, (S.search m).event = some (s,i) → a ≤ s → t ≤ s := by
    intro m s i hit has
    rcases lt_trichotomy m n with hm | rfl | hm
    · obtain ⟨u,j,he,hua⟩ := hbefore m hm
      have heq := Option.some.inj (hit.symm.trans he)
      cases heq
      linarith
    · exact hslot s i hit
    · have hn : ∃ u j, (S.search n).event = some (u,j) := by
        cases he : (S.search n).event with
        | some v => exact ⟨v.1,v.2,rfl⟩
        | none =>
          have hnone : ∀ k, n ≤ k → (S.search k).event = none := by
            intro k hk
            induction k, hk using Nat.le_induction with
            | base => exact he
            | succ k _ ih => exact S.terminal k ih
          simp [hnone m hm.le] at hit
      obtain ⟨u,j,he⟩ := hn
      have hs := native_event_separated S hm he hit
      linarith [hslot u j he, S.positive_pause]
  have exists_by : ∃ t i, (S.search n).event = some (t,i) ∧ t ≤ d := by
    by_contra h
    have hdslot : ∀ s i, (S.search n).event = some (s,i) → d ≤ s := by
      intro s i he
      by_contra hs
      exact h ⟨s,i,he,(lt_of_not_ge hs).le⟩
    have hq := (hread d ⟨had,le_rfl⟩ (hprefix had hdslot)).2 rfl
    obtain ⟨t,i,he,htd⟩ := native_qualified_by (S.search n)
      ⟨hrelease.trans had,hdH⟩ right hq
    exact h ⟨t,i,he,htd⟩
  obtain ⟨t,i,he,htd⟩ := exists_by
  have hat := hafter t i he
  have hp := hprefix hat (fun s j hs ↦ by
    have heq := Option.some.inj (he.symm.trans hs)
    cases heq
    exact le_rfl)
  have hi : i = right := by
    by_contra hn
    exact (not_lt_of_ge ((S.search n).attained t i he).2.2)
      ((hread t ⟨hat,htd⟩ hp).1 i hn)
  subst i
  exact ⟨n,t,⟨hat,htd⟩,he,hp⟩

end
end MindFormal
