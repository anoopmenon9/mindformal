import MindFormal.Run.NativeWriterKernel
set_option linter.style.header false

namespace MindFormal.RetellingSeparation
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- A proved absent direction in the full original row. The only path
allowance is for the actual projected innovation, and loss stays adapted. -/
theorem absent_projection_retention (R : PhysicalGlobalData N n T Λ)
    (i : Fin N) (b : Fin N → ℝ) {t B : ℝ} (ht : 0 ≤ t)
    (hμ : ∀ u ∈ Icc 0 t, 0 ≤ ProjectedHistory.loss R i u)
    (hp : ∀ u ∈ Icc 0 t, ∑ j, b j * R.p u j = 0)
    (hB : ∀ u ∈ Icc 0 t, |ProjectedHistory.noise R i b u| ≤ B) :
    |ProjectedHistory.row R i b t-doseRetention (ProjectedHistory.loss R i) t*
      ProjectedHistory.row R i b 0| ≤ 2*B := by
  have he := ProjectedHistory.exposure_history_kernel R i b ht
  have hz : (∫ u in (0:ℝ)..t, doseKernel (ProjectedHistory.loss R i) t u*
      ProjectedHistory.forcing R i b u)=0 := by
    calc
      _ = ∫ _u in (0:ℝ)..t, (0:ℝ) := by
        apply intervalIntegral.integral_congr_Ioo_of_le ht
        intro u hu
        dsimp only
        rw [ProjectedHistory.absent_projected_forcing R i b u (hp u ⟨hu.1.le,hu.2.le⟩),mul_zero]
      _ = 0 := by simp
  rw [hz,add_zero] at he
  have hn := damped_noise_bound ht (ProjectedHistory.loss_integrable R i ht) hμ
    (ProjectedHistory.noise_continuous R i b).continuousOn
    (by simpa only [Real.norm_eq_abs] using hB)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 ⟨le_rfl,ht⟩)
  have hret : 0 < doseRetention (ProjectedHistory.loss R i) t := Real.exp_pos _
  simp only [smul_eq_mul,Real.norm_eq_abs] at hn
  rw [he,add_sub_cancel_left]
  exact hn.trans (by nlinarith)

end
end MindFormal.RetellingSeparation
