import MindFormal.Tools.ActivityConvolution
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
namespace MindFormal.A617Transaction
noncomputable section
open Set MeasureTheory

theorem source_pool (σ J0 KS KI wS wI θ others : ℝ) :
    σ+(J0+KS*wS-θ/2)+(J0+KI*wI+θ/2)+others=
      σ+2*J0+KS*wS+KI*wI+others ∧
    (J0+KS*wS-θ/2)-(J0+KI*wI+θ/2)=KS*wS-KI*wI-θ := by
  constructor <;> ring

theorem expConv_constant {ν : ℝ} (hν : 0 < ν) (x level t : ℝ) :
    expConv ν x (fun _ ↦ level) t=
      Real.exp (-ν*t)*x+(1-Real.exp (-ν*t))*level := by
  rw [expConv_eq,intervalIntegral.integral_mul_const]
  have he := expKernel_integral hν t
  rw [← mul_assoc,he]

theorem expConv_difference {ν x y t : ℝ} {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 t) (hg : IntervalIntegrable g volume 0 t) :
    expConv ν x f t-expConv ν y g t=expConv ν (x-y) (fun s ↦ f s-g s) t := by
  have hi : (∫ s in (0:ℝ)..t,Real.exp (ν*s)*(f s-g s))=
      (∫ s in (0:ℝ)..t,Real.exp (ν*s)*f s)-(∫ s in (0:ℝ)..t,Real.exp (ν*s)*g s) := by
    simp only [mul_sub]
    exact intervalIntegral.integral_sub
      (hf.continuousOn_mul (by fun_prop)) (hg.continuousOn_mul (by fun_prop))
  unfold expConv
  rw [hi]
  ring

/-- A sharp initial-difference coefficient and complete target allowance.
The targets may vary arbitrarily inside the stated corridor. -/
theorem source_convolution_error {ν x level t d0 dT : ℝ} {f : ℝ → ℝ}
    (hν : 0 < ν) (ht : 0 ≤ t) (hf : IntervalIntegrable f volume 0 t)
    (hi : |x| ≤ d0) (hT : ∀ s ∈ Icc 0 t, |f s-level| ≤ dT) :
    |expConv ν x f t-(1-Real.exp (-ν*t))*level| ≤
      Real.exp (-ν*t)*d0+dT*(1-Real.exp (-ν*t)) := by
  have hu := expConv_mono hν ht (abs_le.mp hi).2 hf
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ level+dT) volume 0 t)
    (fun s hs ↦ by linarith [(abs_le.mp (hT s hs)).2])
  have hl := expConv_mono hν ht (abs_le.mp hi).1
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ level-dT) volume 0 t) hf
    (fun s hs ↦ by linarith [(abs_le.mp (hT s hs)).1])
  rw [expConv_constant hν] at hu hl
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

end
end MindFormal.A617Transaction
