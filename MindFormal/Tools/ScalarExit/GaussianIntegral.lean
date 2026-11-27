import MindFormal.Tools.ScalarExit.TaylorBounds
import MindFormal.Tools.ScalarExit.ReferenceBill
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
namespace MindFormal.ScalarExit
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

/-- The deterministic-block mass is an explicit finite Gaussian integral. -/
theorem gaussian_window (h : ℝ≥0) (hh : h≠0) (a : ℝ) (ha : 0 ≤ a) :
    (gaussianReal 0 h).real (Icc (-a) a)=
      (∫ z in (-a)..a,Real.exp (-(z^2)/(2*h)))/Real.sqrt (2*Real.pi*h) := by
  rw [Measure.real,gaussianReal_apply_eq_integral 0 hh,
    ENNReal.toReal_ofReal (integral_nonneg (fun z ↦ gaussianPDFReal_nonneg 0 h z))]
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith : -a ≤ a)]
  simp only [gaussianPDFReal,sub_zero,intervalIntegral.integral_const_mul]
  ring

end
end MindFormal.ScalarExit
