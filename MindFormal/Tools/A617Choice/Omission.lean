import Mathlib

set_option linter.style.header false

namespace MindFormal.A617Choice
noncomputable section

/-- Full forcing at W_ij=0, including the positive binding contribution. -/
theorem omission_binding {β M C e S x : ℝ}
    (hβ : β < 1) (hM : 0 < M) (hC : 0 ≤ C) :
    M * C * ((1 - β) * (e - S) + β * x) < 0 ↔ 0 < C ∧ β * x / (1 - β) < S - e := by
  have hb : 0 < 1 - β := sub_pos.mpr hβ
  constructor
  · intro h
    have hc : 0 < C := by
      by_contra hn
      have hz : C = 0 := le_antisymm (le_of_not_gt hn) hC
      rw [hz, mul_zero, zero_mul] at h
      exact lt_irrefl 0 h
    have hn : (1 - β) * (e - S) + β * x < 0 := by
      by_contra hn
      exact not_lt_of_ge (mul_nonneg (mul_nonneg hM.le hC) (le_of_not_gt hn)) h
    exact ⟨hc, (div_lt_iff₀ hb).2 (by nlinarith)⟩
  · rintro ⟨hc, hh⟩
    have ht := (div_lt_iff₀ hb).1 hh
    exact mul_neg_of_pos_of_neg (mul_pos hM hc) (by nlinarith)

end
end MindFormal.A617Choice
