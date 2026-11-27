import MindFormal.Tools.ExponentialDose

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.PrivatePaper
noncomputable section
open Set MeasureTheory

/-- The complete forcing contrast spends at most its bound, since the
relaxation kernel has total mass at most one. The display may change at
the entering instant; the open left endpoint has zero integration mass. -/
theorem forcing_contrast_bound {ν H b : ℝ} {F : ℝ → ℝ}
    (hH : 0 ≤ H) (hν : 0 ≤ ν) (hb : 0 ≤ b)
    (hF : IntervalIntegrable F volume 0 H)
    (hbound : ∀ s ∈ Ioc (0 : ℝ) H,|F s| ≤ ν*b) :
    |∫ s in (0 : ℝ)..H,doseKernel (fun _ ↦ ν) H s*F s| ≤ b := by
  let μ : ℝ → ℝ := fun _ ↦ ν
  have hμ : IntervalIntegrable μ volume 0 H := intervalIntegrable_const
  have hi := hF.continuousOn_mul (doseKernel_continuousOn hμ)
  have hm := (doseKernel_loss_integrable hμ).mul_const b
  have hn := intervalIntegral.norm_integral_le_integral_norm
    (μ := volume) (f := fun s ↦ doseKernel μ H s*F s) hH
  have he := intervalIntegral.integral_mono_on_of_le_Ioo hH hi.norm hm
    (fun s hs ↦ by
      rw [norm_mul,Real.norm_eq_abs,abs_of_pos (doseKernel_pos μ H s),Real.norm_eq_abs]
      have hh := mul_le_mul_of_nonneg_left
        (hbound s ⟨hs.1,hs.2.le⟩) (doseKernel_pos μ H s).le
      simpa only [μ,mul_assoc] using hh)
  rw [intervalIntegral.integral_mul_const,doseKernel_loss_mass hμ] at he
  simp only [Real.norm_eq_abs] at hn he
  have hp : 0<doseRetention μ H := Real.exp_pos _
  have hr := doseRetention_le_one hH (fun _ _ ↦ hν)
  exact (hn.trans he).trans (by nlinarith)

end
end MindFormal.A695LogicPaper.PrivatePaper
