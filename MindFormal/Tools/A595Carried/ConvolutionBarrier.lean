import MindFormal.Tools.ActivityConvolution

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried
noncomputable section
open Set MeasureTheory

theorem expConv_constant {ν : ℝ} (hν : 0<ν) (c t : ℝ) :
    expConv ν c (fun _ ↦ c) t=c := by
  rw [expConv_eq,intervalIntegral.integral_mul_const]
  have h := expKernel_integral hν t
  linear_combination c*h

/-- A lower bound for the target and the entering state gives a lower
bound for the full convolution, including its original entering term. -/
theorem expConv_lower {ν c x t : ℝ} {f : ℝ → ℝ}
    (hν : 0<ν) (ht : 0≤ t) (hx : c≤ x)
    (hf : IntervalIntegrable f volume 0 t) (hl : ∀ s∈Icc 0 t,c≤ f s) :
    c≤ expConv ν x f t := by
  rw [← expConv_constant hν c t]
  exact expConv_mono hν ht hx intervalIntegrable_const hf hl

end
end MindFormal.A595Carried
