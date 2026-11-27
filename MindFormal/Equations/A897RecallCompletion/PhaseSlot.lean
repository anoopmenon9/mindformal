import MindFormal.Equations.NativeComparison
import MindFormal.Equations.NativeRecursion

set_option linter.style.header false
set_option linter.style.longLine false

/-! Select the first actual V slot not preceding a phase. A failed search
is included. No successful label or reporting itinerary is supplied. -/
namespace MindFormal.A897RecallCompletion
noncomputable section
open Set
attribute [local instance] Classical.propDecidable

variable {N : ℕ} {g f : ℝ → Fin N → ℝ} {H pause : ℝ}

def slotAfter (S : NativeSchedule g f H pause) (s : ℝ) (k : ℕ) : Prop :=
  ∀ t i, (S.search k).event = some (t, i) → s ≤ t

theorem exists_slotAfter (S : NativeSchedule g f H pause) (s : ℝ) :
    ∃ k, slotAfter S s k := by
  refine ⟨⌊H / pause⌋₊ + 1, ?_⟩
  intro t i he
  have h := native_event_index_cap S he
  omega

def phaseSlot (S : NativeSchedule g f H pause) (s : ℝ) : ℕ :=
  Nat.find (exists_slotAfter S s)

theorem phaseSlot_after (S : NativeSchedule g f H pause) (s : ℝ) :
    slotAfter S s (phaseSlot S s) := Nat.find_spec (exists_slotAfter S s)

theorem phaseSlot_prior (S : NativeSchedule g f H pause) (s : ℝ) :
    ∀ k < phaseSlot S s, ∀ t i, (S.search k).event = some (t, i) → t < s := by
  intro k hk t i he
  have hn := Nat.find_min (exists_slotAfter S s) hk
  by_contra h
  apply hn
  intro u j hu
  have hp := Option.some.inj (he.symm.trans hu)
  have ht : t = u := congrArg Prod.fst hp
  simpa only [← ht] using le_of_not_gt h

/-- The remaining V pause is inherited from the last actual answer.
It is at most one pause after phase onset even on failure branches. -/
theorem phaseSlot_release (S : NativeSchedule g f H pause) {s : ℝ} (hs : 0 ≤ s) :
    S.release (phaseSlot S s) ≤ s + pause := by
  cases hk : phaseSlot S s with
  | zero => rw [S.initial_release]; linarith [S.positive_pause]
  | succ k =>
    have hn := Nat.find_min (exists_slotAfter S s)
      (show k < phaseSlot S s by rw [hk]; omega)
    cases he : (S.search k).event with
    | none => exact False.elim (hn (by intro t i hi; simp [he] at hi))
    | some p =>
      have ht := phaseSlot_prior S s k (by rw [hk]; omega) p.1 p.2 he
      rw [S.next_release k p.1 p.2 he]
      linarith

def phaseStop (S : NativeSchedule g f H pause) (s : ℝ) : ℝ :=
  match (S.search (phaseSlot S s)).event with
  | none => H
  | some p => p.1

theorem phaseStop_bounds (S : NativeSchedule g f H pause) {s : ℝ} (hs : s ≤ H) :
    phaseStop S s ∈ Icc s H := by
  unfold phaseStop
  split
  · exact ⟨hs, le_rfl⟩
  · rename_i p he
    exact ⟨phaseSlot_after S s p.1 p.2 he, ((S.search _).attained _ _ he).2.1⟩

/-- Any later actual event forces the selected first slot to be an
actual event too, at no later time. Terminal failures are not skipped. -/
theorem phaseSlot_before_event (S : NativeSchedule g f H pause) {s t : ℝ}
    {k : ℕ} {i : Fin N} (hst : s ≤ t) (he : (S.search k).event = some (t, i)) :
    ∃ u ≤ t, ∃ j, (S.search (phaseSlot S s)).event = some (u, j) := by
  have hk : phaseSlot S s ≤ k := Nat.find_min' (exists_slotAfter S s) (by
    intro u j hu
    have hp := Option.some.inj (he.symm.trans hu)
    exact hst.trans_eq (congrArg Prod.fst hp))
  cases hf : (S.search (phaseSlot S s)).event with
  | none =>
    have hn : ∀ l, phaseSlot S s ≤ l → (S.search l).event = none := by
      intro l hl
      induction l, hl using Nat.le_induction with
      | base => exact hf
      | succ l _ ih => exact S.terminal l ih
    rw [hn k hk] at he
    contradiction
  | some p =>
    refine ⟨p.1, ?_, p.2, rfl⟩
    rcases hk.eq_or_lt with h | h
    · rw [h] at hf
      have hp := Option.some.inj (hf.symm.trans he)
      exact (congrArg Prod.fst hp).le
    · linarith [native_event_separated S h hf he, S.positive_pause]

/-- A high endpoint cannot be deferred. Only guards before the actual
first event or phase end are needed to identify its label. -/
theorem phaseSlot_event_of_qualified (S : NativeSchedule g f H pause) {s : ℝ}
    (i : Fin N) (hrel : S.release (phaseSlot S s) ≤ H)
    (hqualified : (S.search (phaseSlot S s)).event = none → 0 ≤ g H i)
    (rivals : ∀ t ∈ Icc s (phaseStop S s), ∀ j, j ≠ i → g t j < 0) :
    ∃ t ∈ Icc s H, (S.search (phaseSlot S s)).event = some (t, i) := by
  cases he : (S.search (phaseSlot S s)).event with
  | none =>
    exact False.elim ((not_lt_of_ge (hqualified he))
      (((native_none_iff _).mp he) H ⟨hrel, le_rfl⟩ i))
  | some p =>
    have ha := (S.search (phaseSlot S s)).attained p.1 p.2 he
    have hs := phaseSlot_after S s p.1 p.2 he
    have hi : p.2 = i := by
      by_contra hn
      exact (not_lt_of_ge ha.2.2) (rivals p.1 ⟨hs, by simp [phaseStop, he]⟩ p.2 hn)
    exact ⟨p.1, ⟨hs, ha.2.1⟩, by simp only [← hi]⟩

end
end MindFormal.A897RecallCompletion
