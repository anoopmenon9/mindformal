import MindFormal.Tools.A897RecallCompletion.PhaseComparison

set_option linter.style.header false
set_option linter.style.longLine false

/-! The signed numeral credit enters the complete numerator, before
normalization. The remainder retains residue and every signed incoming
relation, including self. No input or value is clamped. -/
namespace MindFormal.A897RecallCompletion
noncomputable section

theorem credit_drive_error {v v₀ A p d₀ d₁ B R Ev eR : ℝ}
    (hd : 0 ≤ d₁) (hcredit : |v - (v₀ + A * p)| ≤ Ev)
    (hpositive : Ev ≤ v₀ + A * p)
    (hremainder : |R - (B - d₀ - d₁ * v₀)| ≤ eR)
    (hinput : 0 ≤ B + d₁ * A * p) :
    0 ≤ v ∧
      |max (d₀ + d₁ * |v| + R) 0 - (B + d₁ * A * p)| ≤ d₁ * Ev + eR := by
  have hv : 0 ≤ v := by linarith [(abs_le.mp hcredit).1]
  refine ⟨hv, ?_⟩
  have he : d₀ + d₁ * |v| + R - (B + d₁ * A * p) =
      d₁ * (v - (v₀ + A * p)) + (R - (B - d₀ - d₁ * v₀)) := by
    rw [abs_of_nonneg hv]
    ring
  calc
    |max (d₀ + d₁ * |v| + R) 0 - (B + d₁ * A * p)| =
        |max (d₀ + d₁ * |v| + R) 0 - max (B + d₁ * A * p) 0| := by
          rw [max_eq_left hinput]
    _ ≤ |d₀ + d₁ * |v| + R - (B + d₁ * A * p)| :=
      abs_max_sub_max_le_abs _ _ _
    _ = |d₁ * (v - (v₀ + A * p)) + (R - (B - d₀ - d₁ * v₀))| := by rw [he]
    _ ≤ |d₁ * (v - (v₀ + A * p))| + |R - (B - d₀ - d₁ * v₀)| := abs_add_le _ _
    _ ≤ d₁ * Ev + eR := by
      rw [abs_mul, abs_of_nonneg hd]
      exact add_le_add (mul_le_mul_of_nonneg_left hcredit hd) hremainder

end
end MindFormal.A897RecallCompletion
