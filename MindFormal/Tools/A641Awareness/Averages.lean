import Mathlib

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A641Awareness
noncomputable section
open MeasureTheory Set

def timeMean (H : ℝ) (f : ℝ → ℝ) : ℝ := (∫ t in (0:ℝ)..H,f t)/H

/-- Product-minus-means form of the same centered covariance. -/
def timeCov (H : ℝ) (f g : ℝ → ℝ) : ℝ :=
  timeMean H (fun t ↦ f t*g t)-timeMean H f*timeMean H g

theorem timeCov_centered {H : ℝ} (hH : H ≠ 0) (f g : ℝ → ℝ)
    (hf : IntervalIntegrable f volume 0 H) (hg : IntervalIntegrable g volume 0 H)
    (hfg : IntervalIntegrable (fun t ↦ f t*g t) volume 0 H) :
    timeCov H f g=timeMean H (fun t ↦
      (f t-timeMean H f)*(g t-timeMean H g)) := by
  have he : (fun t ↦ (f t-timeMean H f)*(g t-timeMean H g)) =
      fun t ↦ f t*g t-f t*timeMean H g-timeMean H f*g t+
        timeMean H f*timeMean H g := by funext t; ring
  rw [he]
  unfold timeCov timeMean
  rw [intervalIntegral.integral_add
    ((hfg.sub (hf.mul_const _)).sub (hg.const_mul _)) intervalIntegrable_const,
    intervalIntegral.integral_sub (hfg.sub (hf.mul_const _)) (hg.const_mul _),
    intervalIntegral.integral_sub hfg (hf.mul_const _),
    intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const]
  simp only [sub_zero,smul_eq_mul]
  field_simp
  ring

theorem mean_row_rearrange {H γ F C W FC γW ΔW ΔN : ℝ}
    (hH : H ≠ 0) (hγ : γ ≠ 0) (he : ΔW=H*(FC-γW)+ΔN) :
    W=F/γ*C+((FC-F*C)-(γW-γ*W)-ΔW/H+ΔN/H)/γ := by
  field_simp
  nlinarith only [he]

end
end MindFormal.A641Awareness
