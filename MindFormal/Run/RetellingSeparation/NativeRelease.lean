import MindFormal.Run.SupportRecords
set_option linter.style.header false

namespace MindFormal.RetellingSeparation
noncomputable section
open Set

theorem event_at_release {N : ℕ} {guard score : ℝ → Fin N → ℝ} {release H r : ℝ}
    (S : NativeSearch guard score release H) (hr : release = r) (hH : r ≤ H)
    (w : Fin N) (hq : 0 ≤ guard r w)
    (hd : ∀ j, j ≠ w → 0 ≤ guard r j → score r j < score r w) :
    S.event = some (r,w) := by
  obtain ⟨t,ht,he⟩ := native_first_certificate S w
    (L := r) (U := r) hr.le hH
    (by intro t hrt htr; exfalso; rw [hr] at hrt; linarith) hq
    (by
      intro t ht j hj hgj
      have ht0 : t=r := le_antisymm ht.2 ht.1
      subst t
      exact ⟨hq,hd j hj hgj⟩)
  have ht0 : t=r := le_antisymm ht.2 ht.1
  simpa only [ht0] using he

/-- Strict score dominance at each release permits other contents to
qualify. The native search still selects the unique winner immediately. -/
theorem native_schedule_strict {N : ℕ} {guard score : ℝ → Fin N → ℝ} {H pause : ℝ}
    (S : NativeSchedule guard score H pause) (winner : ℕ → Fin N)
    (step : ∀ m : ℕ, (m:ℝ)*pause ≤ H →
      (∀ k < m, (S.search k).event=some ((k:ℝ)*pause,winner k)) →
      0 ≤ guard ((m:ℝ)*pause) (winner m) ∧
      ∀ j, j ≠ winner m → 0 ≤ guard ((m:ℝ)*pause) j →
        score ((m:ℝ)*pause) j < score ((m:ℝ)*pause) (winner m)) :
    ∀ m : ℕ, (m:ℝ)*pause ≤ H →
      (S.search m).event=some ((m:ℝ)*pause,winner m) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    have hprev : ∀ k < m, (S.search k).event=some ((k:ℝ)*pause,winner k) := by
      intro k hk
      exact ih k hk ((mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le)
        S.positive_pause.le).trans hm)
    have hrel : S.release m=(m:ℝ)*pause := by
      cases m with
      | zero => simpa using S.initial_release
      | succ k =>
        rw [S.next_release k _ _ (hprev k (Nat.lt_succ_self k))]
        push_cast
        ring
    obtain ⟨hq,hd⟩ := step m hm hprev
    exact event_at_release (S.search m) hrel hm (winner m) hq hd

end
end MindFormal.RetellingSeparation
