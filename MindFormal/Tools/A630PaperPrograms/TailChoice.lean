import Mathlib

set_option linter.style.header false

namespace MindFormal.A630PaperPrograms
noncomputable section

/-- One positive constant amplitude prices two finite Gaussian row families.
It is chosen for a design tolerance, before any later program is run. -/
theorem positive_tail_choice (A B bx bw δ : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hx : 0 < bx) (hw : 0 < bw) (hδ : 0 < δ) :
    ∃ σ : ℝ, 0 < σ ∧
      A * Real.exp (-(bx^2 / (2 * σ^2))) +
        B * Real.exp (-(bw^2 / (2 * σ^2))) < δ := by
  let a := (A + B) / δ
  let b := min bx bw
  let σ := b / (a + 1)
  have ha : 0 < a := div_pos (add_pos hA hB) hδ
  have hb : 0 < b := lt_min hx hw
  have hs : 0 < σ := div_pos hb (by linarith)
  have hex (z : ℝ) (hz : b ≤ z) : Real.exp (-(z^2 / (2 * σ^2))) < 1 / a := by
    have hz₀ : 0 ≤ z := hb.le.trans hz
    have he : b^2 / (2 * σ^2) = (a + 1)^2 / 2 := by
      dsimp [σ]
      field_simp
    have hq : (a + 1)^2 / 2 ≤ z^2 / (2 * σ^2) := by
      rw [← he]
      exact div_le_div_of_nonneg_right ((sq_le_sq₀ hb.le hz₀).mpr hz) (by positivity)
    have hr := Real.add_one_le_exp (z^2 / (2 * σ^2))
    have hbig : a < Real.exp (z^2 / (2 * σ^2)) := by
      nlinarith [sq_nonneg (a - 1)]
    rw [Real.exp_neg, one_div]
    exact (inv_lt_inv₀ (Real.exp_pos _) ha).mpr hbig
  have hx' := hex bx (min_le_left _ _)
  have hw' := hex bw (min_le_right _ _)
  refine ⟨σ, hs, ?_⟩
  calc
    _ < A * (1 / a) + B * (1 / a) :=
      add_lt_add (mul_lt_mul_of_pos_left hx' hA) (mul_lt_mul_of_pos_left hw' hB)
    _ = δ := by dsimp [a]; field_simp

end
end MindFormal.A630PaperPrograms
