import MindFormal.Tools.CompanionAttention.FailureTransfer

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A881RecallReports
noncomputable section

/-- Subtract two tracked coordinates using the entering DIFFERENCE
error, rather than charging two independent entering-state errors. -/
theorem detail_difference_error {xe xd xe₀ xd₀ θe θd α eb δ : ℝ}
    (hα : 0 ≤ α) (hstart : |xe₀ - xd₀| ≤ eb)
    (he : |xe - (α * xe₀ + (1 - α) * θe)| ≤ δ)
    (hd : |xd - (α * xd₀ + (1 - α) * θd)| ≤ δ) :
    |(xe - xd) - (1 - α) * (θe - θd)| ≤ α * eb + 2 * δ := by
  have hi := abs_le.mp hstart
  have hli := mul_le_mul_of_nonneg_left hi.1 hα
  have hui := mul_le_mul_of_nonneg_left hi.2 hα
  exact abs_le.mpr ⟨by nlinarith [(abs_le.mp he).1, (abs_le.mp hd).2],
    by nlinarith [(abs_le.mp he).2, (abs_le.mp hd).1]⟩

theorem detail_positive_pool_difference {Je Jd P g J₀ Xc we wd : ℝ}
    (he : Je = J₀ + Xc * we) (hd : Jd = J₀ + Xc * wd)
    (hqe : 0 ≤ Je / P - g) (hqd : 0 ≤ Jd / P - g) :
    max (Je / P - g) 0 - max (Jd / P - g) 0 = Xc / P * (we - wd) := by
  rw [max_eq_left hqe, max_eq_left hqd, he, hd]
  ring

end
end MindFormal.A881RecallReports
