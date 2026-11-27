import MindFormal.Run.NativeLocality
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set
attribute [local instance] Classical.propDecidable

/-- 02.12: one clock accepts its next hit exactly when it occurs at the
selected merged switch time. Both clocks use this operation at that same time. -/
def nativeAdvance {N : ℕ} {g v : ℝ → Fin N → ℝ} {H pause : ℝ}
    (s : NativeSchedule g v H pause) (n : ℕ) (a : ℝ) : ℕ :=
  if ∃ i, (s.search n).event = some (a, i) then n+1 else n

/-- 02.12: advancing a native prefix at a changes none of its strict past
at a. Finite labels, any native schedule/index/time suffice. This is an
algebraic lemma used for the constant-additive-driver coupled construction. -/
theorem nativeAdvance_past {N : ℕ} {g v : ℝ → Fin N → ℝ} {H pause : ℝ}
    (s : NativeSchedule g v H pause) (n : ℕ) (a : ℝ) :
    actionPast a (nativePrefixHistory s (nativeAdvance s n a)) =
      actionPast a (nativePrefixHistory s n) := by
  unfold nativeAdvance
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    rw [nativePrefixHistory_succ s n i hi]
    exact actionPast_recordAction _ n a a i (by simp [nativePrefixHistory, historyTake]) le_rfl
  · rfl

/-- 02.12: two native schedules have equal finite prefix histories whenever
their first n optional events agree. This concerns typed records only and
requires no probability, amplitude restriction or conclusion about a coupled run. -/
theorem nativePrefixHistory_congr {N : ℕ} {g f v w : ℝ → Fin N → ℝ}
    {H K pause pause' : ℝ} (s : NativeSchedule g v H pause)
    (s' : NativeSchedule f w K pause') (n : ℕ)
    (he : ∀ k < n, (s.search k).event = (s'.search k).event) :
    nativePrefixHistory s n = nativePrefixHistory s' n := by
  apply Subtype.ext
  funext k
  by_cases hk : k < n
  · simp [nativePrefixHistory, historyTake, nativeActionHistory, hk, he k hk]
  · simp [nativePrefixHistory, historyTake, hk]

/-- 02.12: if every slot before n is occupied, so is every slot in its
advance at a. Only an actual hit at a can enlarge the prefix, and no event
existence or continuation property is assumed beyond those native witnesses. -/
theorem nativeAdvance_occupied {N : ℕ} {g v : ℝ → Fin N → ℝ} {H pause : ℝ}
    (s : NativeSchedule g v H pause) (n : ℕ) (a : ℝ)
    (hn : ∀ k < n, ∃ p, (s.search k).event = some p) :
    ∀ k < nativeAdvance s n a, ∃ p, (s.search k).event = some p := by
  unfold nativeAdvance
  split_ifs with h
  · intro k hk
    by_cases hkn : k < n
    · exact hn k hkn
    · have he : k = n := by omega
      subst k
      obtain ⟨i, hi⟩ := h
      exact ⟨(a, i), hi⟩
  · exact hn

/-- 02.12: advancing at a preserves the fact that all accepted hits occur
no later than a. The old prefix must already obey that bound; the only new
slot, when present, has exactly time a. This is deterministic finite-record algebra. -/
theorem nativeAdvance_times {N : ℕ} {g v : ℝ → Fin N → ℝ} {H pause : ℝ}
    (s : NativeSchedule g v H pause) (n : ℕ) (a : ℝ)
    (hn : ∀ k < n, ∀ t i, (s.search k).event = some (t, i) → t ≤ a) :
    ∀ k < nativeAdvance s n a, ∀ t i, (s.search k).event = some (t, i) → t ≤ a := by
  unfold nativeAdvance
  split_ifs with h
  · intro k hk t i he
    by_cases hkn : k < n
    · exact hn k hkn t i he
    · have hkn : k = n := by omega
      subst k
      obtain ⟨j, hj⟩ := h
      have ht := congrArg Prod.fst (Option.some.inj (he.symm.trans hj))
      exact ht.le
  · exact hn

/-- 02.12: equality of the last accepted event fixes the next refractory
release. For the empty prefix the two initial releases are zero. All earlier
slots are assumed occupied and equal, but no future release equality is assumed. -/
theorem native_release_eq_of_prefix {N : ℕ} {g f v w : ℝ → Fin N → ℝ}
    {H K pause : ℝ} (s : NativeSchedule g v H pause)
    (s' : NativeSchedule f w K pause) (n : ℕ)
    (he : ∀ k < n, ∃ p, (s.search k).event = some p ∧ (s'.search k).event = some p) :
    s.release n = s'.release n := by
  cases n with
  | zero => exact s.initial_release.trans s'.initial_release.symm
  | succ n =>
    obtain ⟨p, hp, hp'⟩ := he n (by omega)
    exact (s.next_release n p.1 p.2 hp).trans (s'.next_release n p.1 p.2 hp').symm

/-- 02.12: deferral of the first unaccepted slot makes the finite prefix
the whole native history. Terminal propagation proves that every later slot
is empty; finite-record completeness is concluded, not supplied. -/
theorem nativePrefixHistory_complete {N : ℕ} {g v : ℝ → Fin N → ℝ} {H pause : ℝ}
    (s : NativeSchedule g v H pause) (n : ℕ) (hn : (s.search n).event = none) :
    nativePrefixHistory s n = nativeActionHistory s := by
  apply Subtype.ext
  funext k
  by_cases hk : k < n
  · simp [nativePrefixHistory, historyTake, hk]
  · have he := native_terminal_after s n k (le_of_not_gt hk) hn
    simp [nativePrefixHistory, historyTake, nativeActionHistory, hk, he]

end
end MindFormal
