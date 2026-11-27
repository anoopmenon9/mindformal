import MindFormal.Run.NativeHistory

set_option linter.style.header false
set_option linter.style.longLine false

/-!
G19's native-release corner (RC9.9, RC10.4): every race of a clock that the corner lists fires at
its known refractory release, the k-th at k pauses, with the eligible winner of largest score and
fixed priority; after the listed events no content qualifies through the horizon. On any native
schedule of those reads the timed record is then exactly the listed one: no event-time root is
solved.
-/

namespace MindFormal.A726AnalyticReference
noncomputable section
open Set

/-- The corner's listed record for one clock: its first `count` releases fire at once, release k
at k pauses, with the listed winners; no later slot is occupied. -/
def cornerHistory {N : ℕ} (pause : ℝ) (count : ℕ) (winner : ℕ → Fin N) :
    FiniteActionHistory (Fin N) :=
  ⟨fun k ↦ if k < count then ((k : ℝ) * pause, Sum.inl (winner k)) else emptyActionSlot (Fin N),
    ⟨count, fun k hk ↦ by simp [not_lt.mpr hk]⟩⟩

theorem cornerHistory_chronological {N : ℕ} {pause : ℝ} (hp : 0 < pause) (count : ℕ)
    (winner : ℕ → Fin N) : ChronologicalHistory (cornerHistory pause count winner) := by
  refine ⟨fun k c hk ↦ ?_, fun k m c d hkm hk hm ↦ ?_, fun k m d hkm hm ↦ ?_, fun k hk ↦ ?_⟩
  · by_cases h : k < count
    · simp only [cornerHistory, ite_eq_left h]; positivity
    · simp [cornerHistory, ite_eq_right h, emptyActionSlot] at hk
  · by_cases h : m < count
    · have hk' : k < count := hkm.trans h
      simp only [cornerHistory, ite_eq_left h, ite_eq_left hk']
      exact mul_lt_mul_of_pos_right (by exact_mod_cast hkm) hp
    · simp [cornerHistory, ite_eq_right h, emptyActionSlot] at hm
  · by_cases h : m < count
    · exact ⟨winner k, by simp [cornerHistory, ite_eq_left (hkm.trans h)]⟩
    · simp [cornerHistory, ite_eq_right h, emptyActionSlot] at hm
  · by_cases h : k < count
    · simp [cornerHistory, ite_eq_left h] at hk
    · simp [cornerHistory, ite_eq_right h]

/-- On any native schedule whose reads meet the corner's release conditions, the k-th event is
the listed one for k < count and absent afterwards. -/
theorem schedule_corner {N : ℕ} {g v : ℝ → Fin N → ℝ} {H p : ℝ} (S : NativeSchedule g v H p)
    {count : ℕ} {w : ℕ → Fin N} (hle : ∀ k < count, (k : ℝ) * p ≤ H)
    (fire : ∀ k < count, 0 ≤ g (k * p) (w k) ∧ ∀ j, 0 ≤ g (k * p) j →
      v (k * p) j ≤ v (k * p) (w k) ∧ (v (k * p) j = v (k * p) (w k) → w k ≤ j))
    (stop : ∀ t ∈ Icc ((count : ℝ) * p) H, ∀ j, g t j < 0) :
    ∀ k, (S.search k).event = if k < count then some ((k : ℝ) * p, w k) else none := by
  -- an event at a release that is a listed one
  have hfire : ∀ k < count, S.release k = k * p → (S.search k).event = some ((k : ℝ) * p, w k) := by
    intro k hk hr
    obtain ⟨hq, hmax⟩ := fire k hk
    cases he : (S.search k).event with
    | none =>
      have := (S.search k).deferred he (k * p) ⟨hr.le, hle k hk⟩ (w k)
      linarith
    | some e =>
      obtain ⟨t, i⟩ := e
      obtain ⟨h1, h2, h3⟩ := (S.search k).attained t i he
      rw [hr] at h1
      have ht : t = k * p := by
        by_contra hne
        have := (S.search k).earliest t i he (k * p) hr.le (lt_of_le_of_ne h1 (Ne.symm hne)) (w k)
        linarith
      subst ht
      have hv := (S.search k).maximal _ i he (w k) hq
      obtain ⟨hv', hpr⟩ := hmax i h3
      have heq : v (k * p) (w k) = v (k * p) i := le_antisymm hv hv'
      have hi : i = w k := le_antisymm ((S.search k).priority _ i he (w k) hq heq) (hpr heq.symm)
      rw [hi]
  -- the releases of the listed slots
  have hrel : ∀ k ≤ count, S.release k = k * p := by
    intro k
    induction k with
    | zero => intro _; simp [S.initial_release]
    | succ k ih =>
      intro hk
      have he := hfire k (by omega) (ih (by omega))
      rw [S.next_release k _ _ he]
      push_cast; ring
  have hnone : (S.search count).event = none := by
    cases he : (S.search count).event with
    | none => rfl
    | some e =>
      obtain ⟨h1, h2, h3⟩ := (S.search count).attained e.1 e.2 he
      rw [hrel count le_rfl] at h1
      have := stop e.1 ⟨h1, h2⟩ e.2
      linarith
  intro k
  by_cases hk : k < count
  · rw [ite_eq_left hk]; exact hfire k hk (hrel k hk.le)
  · rw [ite_eq_right hk]; exact native_terminal_after S count k (not_lt.mp hk) hnone

/-- The world's record of such a schedule is the listed one. -/
theorem nativeActionHistory_corner {N : ℕ} {g v : ℝ → Fin N → ℝ} {H p : ℝ}
    (S : NativeSchedule g v H p) {count : ℕ} {w : ℕ → Fin N}
    (he : ∀ k, (S.search k).event = if k < count then some ((k : ℝ) * p, w k) else none) :
    nativeActionHistory S = cornerHistory p count w := by
  apply Subtype.ext
  funext k
  simp only [nativeActionHistory, cornerHistory, he k]
  split_ifs <;> rfl

end
end MindFormal.A726AnalyticReference
