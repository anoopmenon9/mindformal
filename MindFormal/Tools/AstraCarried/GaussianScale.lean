import Mathlib

set_option linter.style.header false

namespace MindFormal.AstraCarried
noncomputable section

/-- A strictly positive original noise size for a specified finite
excursion bill. Choosing it never changes the source catalogue. -/
def gaussianScale (b H A ε : ℝ) : ℝ := b / Real.sqrt (2 * H * Real.log (A / ε))

theorem gaussianScale_positive {b H A ε : ℝ}
    (hb : 0 < b) (hH : 0 < H) (hε : 0 < ε) (hεA : ε < A) :
    0 < gaussianScale b H A ε := by
  apply div_pos hb (Real.sqrt_pos.mpr _)
  have hl : 0 < Real.log (A / ε) := Real.log_pos ((lt_div_iff₀ hε).mpr (by linarith))
  positivity

/-- Exact calibration of the dependence-free finite-row bill. -/
theorem gaussianScale_calibration {b H A ε : ℝ}
    (hb : 0 < b) (hH : 0 < H) (hε : 0 < ε) (hεA : ε < A) :
    A * Real.exp (-(b ^ 2 / (2 * gaussianScale b H A ε ^ 2 * H))) = ε := by
  have hA : 0 < A := hε.trans hεA
  have hl : 0 < Real.log (A / ε) := Real.log_pos ((lt_div_iff₀ hε).mpr (by linarith))
  have hd : 0 < 2 * H * Real.log (A / ε) := by positivity
  have he := gaussianScale_positive hb hH hε hεA
  have hden : 2 * gaussianScale b H A ε ^ 2 * H * Real.log (A / ε) = b ^ 2 := by
    unfold gaussianScale
    field_simp
    rw [Real.sq_sqrt hd.le]
  have hr : b ^ 2 / (2 * gaussianScale b H A ε ^ 2 * H) = Real.log (A / ε) := by
    apply (div_eq_iff (by positivity : 2 * gaussianScale b H A ε ^ 2 * H ≠ 0)).mpr
    nlinarith [hden]
  rw [hr, Real.exp_neg, Real.exp_log (div_pos hA hε)]
  field_simp

end
end MindFormal.AstraCarried
