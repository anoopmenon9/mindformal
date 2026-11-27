import MindFormal.Tools.A595Carried.OmissionFilters

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A595Carried
noncomputable section
open Set MeasureTheory

/-- Endpoint changes in a finite presentation add no impulse to the
activity convolution. Interior forcing order suffices for its comparison. -/
theorem conv_mono_Ioo {x y t : ℝ} {T U : ℝ → ℝ} (ht : 0 ≤ t)
    (hT : IntervalIntegrable T volume 0 t) (hU : IntervalIntegrable U volume 0 t)
    (hxy : x ≤ y) (hTU : ∀ s ∈ Ioo 0 t, T s ≤ U s) :
    expConv 1 x T t ≤ expConv 1 y U t := by
  rw [expConv_eq,expConv_eq]
  simp only [one_mul,neg_one_mul]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left hxy (Real.exp_pos _).le
  · have hc : Continuous (fun s : ℝ ↦ Real.exp (-(t-s))) := by fun_prop
    exact intervalIntegral.integral_mono_on_of_le_Ioo ht
      (hT.continuousOn_mul hc.continuousOn) (hU.continuousOn_mul hc.continuousOn)
      (fun s hs ↦ mul_le_mul_of_nonneg_left (hTU s hs) (Real.exp_pos _).le)

end
end MindFormal.A595Carried
