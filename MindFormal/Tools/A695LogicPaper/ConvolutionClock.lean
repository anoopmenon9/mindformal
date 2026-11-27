import MindFormal.Tools.ActivityConvolution
import MindFormal.Tools.AstraCarried.TimeScale

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.ShortQuery
noncomputable section
open MeasureTheory

theorem convolution_clock (ν t : ℝ) (f : ℝ → ℝ) :
    expConv ν 0 (fun s ↦ f (ν*s)) t=expConv 1 0 f (ν*t) := by
  have hi := AstraCarried.scaled_integral (fun r ↦ Real.exp r*f r) ν t
  simp only [smul_eq_mul,intervalIntegral.integral_const_mul] at hi
  simp only [expConv,zero_add,one_mul,neg_mul]
  rw [hi]

end
end MindFormal.A695LogicPaper.ShortQuery
