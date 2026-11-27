import Mathlib.Tactic

set_option linter.style.header false

namespace MindFormal.CompanionSharedEvidence
noncomputable section

/-- The sign of a delivery comparison is the sign of its response bracket. -/
theorem delivery_sign (η C a b : ℝ) (hη : 0 < η) (hC : 0 < C) :
    (0 ≤ η * C * (b - a) ↔ a ≤ b) ∧
      (0 < η * C * (b - a) ↔ a < b) := by
  constructor
  · rw [mul_nonneg_iff_of_pos_left (mul_pos hη hC), sub_nonneg]
  · rw [mul_pos_iff_of_pos_left (mul_pos hη hC), sub_pos]

/-- On a vector domain, preserving every nonnegative delivered increment is
exactly isotonicity, with the entire baseline vector freely quantified. -/
theorem delivery_monotone_iff {D : Type*} (k : (D → ℝ) → ℝ) :
    (∀ x h : D → ℝ, (∀ i, 0 ≤ h i) → k x ≤ k (x + h)) ↔ Monotone k := by
  constructor
  · intro hk x y hxy
    have h := hk x (y - x) (fun i ↦ sub_nonneg.mpr (hxy i))
    simpa only [add_sub_cancel] using h
  · intro hk x h hh
    exact hk (fun i ↦ le_add_of_nonneg_right (hh i))

/-- An admissible signed cross-effect has opposite delivery signs. No positive
learning rate changes either sign. -/
theorem cross_effect (η₁ η₂ C h : ℝ) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂)
    (hC : 0 < C) (hh : 0 < h) :
    η₁ * C * (-h) < 0 ∧ 0 < η₂ * C * h ∧ η₁ * C * 0 = 0 := by
  exact ⟨mul_neg_of_pos_of_neg (mul_pos hη₁ hC) (neg_neg_of_pos hh),
    mul_pos (mul_pos hη₂ hC) hh, mul_zero _⟩

/-- The realized increment is signed only after paying the original innovation. -/
theorem signed_history_margin {v₀ v₁ d ξ dstar noise : ℝ}
    (history : v₁ - v₀ = d + ξ) (lower : dstar ≤ d)
    (innovation : |ξ| ≤ noise) (clearance : noise < dstar) : v₀ < v₁ := by
  have := (abs_le.mp innovation).1
  linarith

/-- Both endpoint errors are paid for a reference increment. -/
theorem endpoint_increment_error (a b a₀ b₀ e₀ e₁ : ℝ)
    (ha : |a - a₀| ≤ e₀) (hb : |b - b₀| ≤ e₁) :
    |(b - a) - (b₀ - a₀)| ≤ e₀ + e₁ := by
  have he : (b - a) - (b₀ - a₀) = (b - b₀) - (a - a₀) := by ring
  rw [he]
  exact (abs_sub _ _).trans (by linarith)

end
end MindFormal.CompanionSharedEvidence
