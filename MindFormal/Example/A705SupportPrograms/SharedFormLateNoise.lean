import MindFormal.Example.A705SupportPrograms.SharedFormEvent

set_option linter.style.header false
set_option linter.style.longLine false

/-! Activity increments over many cells: from cell `k` through `n` further cells the activity
driver moves at most `n · 5·10⁻⁸`; after time 14000 any two times differ by at most `2·10⁻⁴`. -/
namespace MindFormal.A705SupportPrograms.Shared
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable (G : PhysicalGlobalData 6 2 Unit Unit)
  (hcell : ∀ k < cellCount, ∀ r ∈ Icc ((k : ℝ) / 100) ((k + 1 : ℝ) / 100), ∀ i : Fin 6,
    |G.driver r.toNNReal (actRow i) - G.driver ((k : ℝ) / 100).toNNReal (actRow i)| ≤ 5 / 10 ^ 8)

include hcell in
theorem cells_noise (k : ℕ) : ∀ n : ℕ, k + n ≤ cellCount → ∀ r ∈ Icc ((k : ℝ) / 100) ((k + n : ℝ) / 100), ∀ i : Fin 6,
    |G.driver r.toNNReal (.inr (.inl i)) - G.driver ((k : ℝ) / 100).toNNReal (.inr (.inl i))| ≤ n * (5 / 10 ^ 8) := by
  intro n
  induction n with
  | zero =>
    intro _ r hr i
    have : r = (k : ℝ) / 100 := le_antisymm (by simpa using hr.2) hr.1
    rw [this, sub_self, abs_zero]; norm_num
  | succ n ih =>
    intro hkn r hr i
    by_cases h1 : r ≤ (k + n : ℝ) / 100
    · exact (ih (by omega) r ⟨hr.1, h1⟩ i).trans (by push_cast; nlinarith)
    · push Not at h1
      have hA := hcell (k + n) (by omega) r ⟨by push_cast; linarith, by push_cast at hr ⊢; linarith [hr.2]⟩ i
      have hB := ih (by omega) ((k + n : ℕ) / 100 : ℝ) ⟨by push_cast; nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)],
        by push_cast; linarith⟩ i
      have hA' : |G.driver r.toNNReal (.inr (.inl i)) - G.driver (((k + n : ℕ) : ℝ) / 100).toNNReal (.inr (.inl i))| ≤
          5 / 10 ^ 8 := hA
      have hn : ((n + 1 : ℕ) : ℝ) * (5 / 10 ^ 8) = (n : ℝ) * (5 / 10 ^ 8) + 5 / 10 ^ 8 := by push_cast; ring
      rw [hn]
      calc _ ≤ |G.driver r.toNNReal (.inr (.inl i)) - G.driver (((k + n : ℕ) : ℝ) / 100).toNNReal (.inr (.inl i))| +
            |G.driver (((k + n : ℕ) : ℝ) / 100).toNNReal (.inr (.inl i)) - G.driver ((k : ℝ) / 100).toNNReal (.inr (.inl i))| :=
            abs_sub_le _ _ _
        _ ≤ _ := by linarith

include hcell in
/-- After time 14000 the activity driver moves at most `2·10⁻⁴` between any two times. -/
theorem late_noise {a r : ℝ} (ha : 14000 ≤ a) (hr : r ∈ Icc a (140183 / 10)) (i : Fin 6) :
    |G.driver r.toNNReal (.inr (.inl i)) - G.driver a.toNNReal (.inr (.inl i))| ≤ 2 / 10 ^ 4 := by
  have h := cells_noise G hcell 1400000 1830 (by unfold cellCount; norm_num)
  have hk : ((1400000 : ℕ) : ℝ) / 100 = 14000 := by norm_num
  have hk' : ((1400000 : ℕ) + (1830 : ℕ) : ℝ) / 100 = 140183 / 10 := by norm_num
  have h1 := h r ⟨by rw [hk]; linarith [hr.1], by rw [hk']; exact hr.2⟩ i
  have h2 := h a ⟨by rw [hk]; exact ha, by rw [hk']; linarith [hr.1, hr.2]⟩ i
  rw [hk] at h1 h2
  rw [abs_sub_comm] at h2
  calc _ ≤ |G.driver r.toNNReal (.inr (.inl i)) - G.driver ((14000 : ℝ)).toNNReal (.inr (.inl i))| +
        |G.driver ((14000 : ℝ)).toNNReal (.inr (.inl i)) - G.driver a.toNNReal (.inr (.inl i))| := abs_sub_le _ _ _
    _ ≤ _ := by linarith

end
end MindFormal.A705SupportPrograms.Shared
