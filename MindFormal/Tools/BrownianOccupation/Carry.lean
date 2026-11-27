import MindFormal.Tools.BrownianOccupation.Blocks
import MindFormal.Tools.BrownianOccupation.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed
set_option linter.style.header false

/-! The Brownian value carried into a long deterministic block is
negligible compared with the square root of its length. The summability
condition here is deterministic; it will be discharged by `blockTime`.
-/

namespace MindFormal.BrownianOccupation
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Summable entering-time/block-length ratios force the normalized
entering values to vanish almost surely. The second moment is proved
from the Brownian law, rather than supplied as a noise assumption. -/
theorem ae_carry_tendsto_zero {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B μ)
    (hm : ∀ t, Measurable (B t)) (s d : ℕ → ℝ≥0)
    (hsum : Summable (fun n ↦ (s n : ℝ) / (d n : ℝ))) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ B (s n) ω / Real.sqrt (d n : ℝ)) atTop (𝓝 0) := by
  let : IsProbabilityMeasure μ := hB.isGaussianProcess.isProbabilityMeasure
  let f : ℕ → Ω → ℝ := fun n ω ↦ (B (s n) ω / Real.sqrt (d n : ℝ)) ^ 2
  have hf (n) : Measurable (f n) := (hm _ |>.div_const _).pow_const _
  have hfn (n) (ω) : 0 ≤ f n ω := sq_nonneg _
  have he (n) : ∫ ω, f n ω ∂μ = (s n : ℝ) / (d n : ℝ) := by
    have he0 := MathFin.ItoIsometryAdapted.integral_increment_sq
      hB.toIsPreBrownianReal (show (0 : ℝ≥0) ≤ s n from bot_le)
    have he1 : ∫ ω, (B (s n) ω) ^ 2 ∂μ = (s n : ℝ) := by
      simpa using (integral_congr_ae (hB.eval_zero_ae_eq_zero.mono
        (fun ω hω ↦ by simp [hω]))).trans he0
    have hform : f n = fun ω ↦ (B (s n) ω) ^ 2 / (d n : ℝ) := by
      funext ω
      simp only [f, div_pow, Real.sq_sqrt (d n).coe_nonneg]
    rw [hform, integral_div, he1]
  have hi (n) : Integrable (f n) μ := by
    have hp := (hB.isGaussianProcess.hasGaussianLaw_eval (s n)).memLp_two.integrable_sq
    simpa only [f, div_pow, Real.sq_sqrt (d n).coe_nonneg] using hp.div_const (d n : ℝ)
  have ht : (∑' n, ∫⁻ ω, ENNReal.ofReal (f n ω) ∂μ) ≠ ∞ := by
    simp_rw [← ofReal_integral_eq_lintegral_ofReal (hi _) (ae_of_all μ (hfn _)), he]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ div_nonneg (s n).coe_nonneg (d n).coe_nonneg) hsum]
    exact ENNReal.ofReal_ne_top
  have hfinite : (∫⁻ ω, ∑' n, ENNReal.ofReal (f n ω) ∂μ) ≠ ∞ := by
    rwa [lintegral_tsum (fun n ↦ (hf n).ennreal_ofReal.aemeasurable)]
  filter_upwards [ae_lt_top (Measurable.tsum (fun n ↦ (hf n).ennreal_ofReal)) hfinite] with ω hω
  have hz := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne)
  have hfz : Tendsto (fun n ↦ f n ω) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_ofReal (hfn _ _), ENNReal.toReal_zero] using hz
  have habs := Real.continuous_sqrt.continuousAt.tendsto.comp hfz
  have habs' : Tendsto (fun n ↦ |B (s n) ω / Real.sqrt (d n : ℝ)|) atTop (𝓝 0) := by
    simpa only [Function.comp_def, f, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using habs
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using habs')

end
end MindFormal.BrownianOccupation
