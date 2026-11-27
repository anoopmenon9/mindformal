import MindFormal.Tools.A595Carried.ConvolutionBarrier

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried
noncomputable section
open Set MeasureTheory

theorem expConv_difference {ν t x y : ℝ} (T S : ℝ → ℝ)
    (hT : IntervalIntegrable T volume 0 t) (hS : IntervalIntegrable S volume 0 t) :
    expConv ν x T t-expConv ν y S t=expConv ν (x-y) (fun s ↦ T s-S s) t := by
  simp only [expConv_eq]
  have hc : Continuous (fun s ↦ Real.exp (-ν*(t-s))) := by fun_prop
  have hiT := hT.continuousOn_mul hc.continuousOn
  have hiS := hS.continuousOn_mul hc.continuousOn
  have he : (∫ s in (0:ℝ)..t,Real.exp (-ν*(t-s))*(T s-S s))=
      (∫ s in (0:ℝ)..t,Real.exp (-ν*(t-s))*T s)-
        ∫ s in (0:ℝ)..t,Real.exp (-ν*(t-s))*S s := by
    rw [← intervalIntegral.integral_sub hiT hiS]
    apply intervalIntegral.integral_congr
    intro s _
    ring
  rw [he]
  ring

theorem expConv_lower_open {ν t c x : ℝ} (hν : 0<ν) (ht : 0≤ t) (hx : c≤ x)
    (T : ℝ → ℝ) (hT : IntervalIntegrable T volume 0 t)
    (lower : ∀ s∈Ioo 0 t,c≤ T s) : c≤ expConv ν x T t := by
  rw [← expConv_constant hν c t,expConv_eq,expConv_eq]
  apply add_le_add (mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le)
  apply mul_le_mul_of_nonneg_left _ hν.le
  exact intervalIntegral.integral_mono_on_of_le_Ioo ht
    (((by fun_prop : Continuous (fun s ↦ Real.exp (-ν*(t-s))*c))).intervalIntegrable 0 t)
    (hT.continuousOn_mul (by fun_prop))
    (fun s hs ↦ mul_le_mul_of_nonneg_left (lower s hs) (Real.exp_pos _).le)

end
end MindFormal.A595Carried
