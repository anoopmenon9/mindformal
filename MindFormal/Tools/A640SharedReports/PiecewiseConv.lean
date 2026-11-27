import MindFormal.Tools.ActivityConvolution

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640SharedReports
noncomputable section
open Set MeasureTheory

/-- Endpoint changes at physical input switches do not change a convolution. -/
theorem expConv_mono_open {ν x y t:ℝ} (hν:0<ν) (ht:0≤t) (hx:x≤y)
    (f g:ℝ→ℝ) (hf:IntervalIntegrable f volume 0 t) (hg:IntervalIntegrable g volume 0 t)
    (hfg:∀ s∈Ioo 0 t,f s≤g s):expConv ν x f t≤expConv ν y g t:=by
  rw [expConv_eq,expConv_eq]
  have hi:(∫ s in 0..t,Real.exp (-ν*(t-s))*f s)≤
      ∫ s in 0..t,Real.exp (-ν*(t-s))*g s:=
    intervalIntegral.integral_mono_on_of_le_Ioo ht (hf.continuousOn_mul (by fun_prop))
      (hg.continuousOn_mul (by fun_prop))
      (fun s hs ↦ mul_le_mul_of_nonneg_left (hfg s hs) (Real.exp_pos _).le)
  exact add_le_add (mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le)
    (mul_le_mul_of_nonneg_left hi hν.le)

end
end MindFormal.A640SharedReports
