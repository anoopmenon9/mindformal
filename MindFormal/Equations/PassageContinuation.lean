import MindFormal.Equations.Histories
import MindFormal.Equations.FirstCrossing
import MindTag
import MindFormal.Equations.NativeCore
set_option linter.style.header false

namespace MindFormal
noncomputable section

/-- 03.2: one more deterministic safe step is exactly current safety followed
by n safe steps from the updated complete history. Both clocks belong to that
history; a projection to physical state is not asserted to be Markov. -/
theorem safeThrough_succ {S : Type*} (F : S → S) (B : Set S) (n : ℕ) :
    safeThrough F B (n + 1) = B ∩ F ⁻¹' safeThrough F B n := by
  ext x
  constructor
  · intro hx
    refine ⟨by simpa using hx 0 (by omega), fun k hk ↦ ?_⟩
    simpa only [Function.iterate_succ_apply] using hx (k + 1) (by omega)
  · rintro ⟨hx, hF⟩ k hk
    cases k with
    | zero => simpa using hx
    | succ k => simpa only [Function.iterate_succ_apply] using hF k (by omega)

/-- 03.2: equality of two consecutive finite safe sets is equivalent to
already reaching the infinite safe set. No finiteness of the history space is
needed; finite stabilization is tested, not presumed. -/
@[clause "03.2" 5]
theorem safeThrough_stabilizes_iff {S : Type*} (F : S → S) (B : Set S) (n : ℕ) :
    safeThrough F B n = safeThrough F B (n + 1) ↔
      safeThrough F B n = safeForever F B := by
  constructor
  · intro h
    apply Set.Subset.antisymm
    · apply safeForever_greatest F B (safeThrough F B n)
      · intro x hx
        simpa using hx 0 (Nat.zero_le n)
      · intro x hx
        rw [h, safeThrough_succ] at hx
        exact hx.2
    · intro x hx k _
      exact hx k
  · intro h
    rw [safeThrough_succ, h, ← safeForever_fixed]

/-- 02.12, 03.7: qualification at any time in a native search interval forces
an attained event no later than that time. Its label may differ from the
qualifying candidate. This derives the event from the native definition. -/
theorem native_qualified_by {N : ℕ} {guard score : ℝ → Fin N → ℝ} {release H t : ℝ}
    (search : NativeSearch guard score release H) (ht : t ∈ Set.Icc release H)
    (i : Fin N) (hi : 0 ≤ guard t i) :
    ∃ s j, search.event = some (s, j) ∧ s ≤ t := by
  cases he : search.event with
  | none => exact False.elim ((not_lt_of_ge hi) (search.deferred he t ht i))
  | some pair =>
    refine ⟨pair.1, pair.2, rfl, ?_⟩
    by_contra h
    exact (not_lt_of_ge hi) (search.earliest pair.1 pair.2 he t ht.1 (lt_of_not_ge h) i)

/-- 03.7 P2: if a finite native record has a last act and no following act by
H, a qualifying deadline places that last act strictly after H-pause. The
finite last-record premise remains explicit; no extra act inside the pause
is inferred from the deadline read. -/
theorem native_recent_last {N : ℕ} {guard score : ℝ → Fin N → ℝ} {H pause t : ℝ}
    (schedule : NativeSchedule guard score H pause) (n : ℕ) (i j : Fin N)
    (hlast : (schedule.search n).event = some (t, i))
    (hnone : (schedule.search (n + 1)).event = none) (hq : 0 ≤ guard H j) :
    H - pause < t ∧ t ≤ H := by
  refine ⟨?_, (schedule.search n).attained t i hlast |>.2.1⟩
  by_contra h
  have hr : schedule.release (n + 1) ≤ H := by
    rw [schedule.next_release n t i hlast]
    linarith
  exact (not_lt_of_ge hq) ((schedule.search (n + 1)).deferred hnone H ⟨hr, le_rfl⟩ j)

end
end MindFormal
