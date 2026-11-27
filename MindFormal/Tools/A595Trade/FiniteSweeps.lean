import MindFormal.Tools.A595Trade.Blocks
set_option linter.style.header false

namespace MindFormal.A595Trade

theorem rankPrefix_sweeps {N K T : ℕ} {h : ℕ → Finset ℕ} (hK : K ≤ N)
    (hr : RankPrefix N K h T)
    (coverage : ∀ m < T, h m ≠ top N K → h (m + 1) ≠ h m)
    (hT : deficit N K (h 0) ≤ T) : h T = top N K := by
  have hb : ∀ m, m ≤ T → deficit N K (h m) ≤ deficit N K (h 0) - m := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hmt : m < T := by omega
      have hi := ih (by omega)
      have hs := hr.2 m hmt
      by_cases ht : h m = top N K
      · rcases hs with he | hd
        · simp only [he, ht, deficit, Nat.sub_self, Nat.zero_le]
        · simp only [ht, deficit, Nat.sub_self] at hd
          omega
      · have hd := hs.resolve_left (coverage m hmt ht)
        omega
  exact (deficit_zero_iff hK (hr.1 T le_rfl).1 (hr.1 T le_rfl).2).mp (by
    have := hb T le_rfl
    omega)

end MindFormal.A595Trade
