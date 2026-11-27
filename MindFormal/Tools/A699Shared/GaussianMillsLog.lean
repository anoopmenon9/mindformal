import MindFormal.Tools.A699Shared.GaussianMillsBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory Filter
open scoped Topology

theorem gaussianMills_log_error_integrable {ν : ℝ} (hν : 0 < ν) :
    IntegrableOn (fun u : ℝ ↦ gaussianMills ν u - 1 / (2 * ν * u)) (Ioi 1) := by
  have hg : IntegrableOn (fun u : ℝ ↦ (1 / (4 * ν ^ 2)) * u ^ (-3 : ℝ)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1)
      (by norm_num : (0 : ℝ) < 1)).const_mul _
  have hm : Measurable (fun u : ℝ ↦ gaussianMills ν u - 1 / (2 * ν * u)) :=
    (gaussianMills_continuous hν).measurable.sub
      (measurable_const.div (measurable_const.mul measurable_id))
  apply hg.mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hup : 0 < u := zero_lt_one.trans hu
  have he := gaussianMills_error hν hup
  rw [norm_sub_rev, Real.norm_eq_abs, abs_of_nonneg he.1]
  convert he.2 using 1
  rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hup.le,
    Real.rpow_natCast]
  ring

/-- Integrating the proved Mills error gives a bounded logarithmic
remainder, uniformly over every endpoint at least one. The constant is a
finite integral, constructed here rather than an assumed asymptotic. -/
theorem gaussianMills_log_bound {ν : ℝ} (hν : 0 < ν) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ R : ℝ, 1 ≤ R →
      |(∫ u in (0 : ℝ)..R, gaussianMills ν u) - (1 / (2 * ν)) * Real.log R| ≤ D := by
  let e := fun u : ℝ ↦ gaussianMills ν u - 1 / (2 * ν * u)
  have he : IntegrableOn e (Ioi 1) := gaussianMills_log_error_integrable hν
  let D := |∫ u in (0 : ℝ)..1, gaussianMills ν u| + ∫ u in Ioi (1 : ℝ), ‖e u‖
  refine ⟨D, add_nonneg (abs_nonneg _) (integral_nonneg fun _ ↦ norm_nonneg _), ?_⟩
  intro R hR
  have hc := gaussianMills_continuous hν
  have hinv : IntervalIntegrable (fun u : ℝ ↦ 1 / (2 * ν * u)) volume 1 R := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hR]
    exact continuousOn_const.div (continuousOn_const.mul continuousOn_id)
      (fun u hu ↦ mul_ne_zero (by positivity) (ne_of_gt (zero_lt_one.trans_le hu.1)))
  have hlog : (∫ u in (1 : ℝ)..R, 1 / (2 * ν * u)) =
      (1 / (2 * ν)) * Real.log R := by
    have heq : (fun u : ℝ ↦ 1 / (2 * ν * u)) = fun u ↦ (1 / (2 * ν)) * u⁻¹ := by
      funext u
      ring
    rw [heq, intervalIntegral.integral_const_mul,
      integral_inv_of_pos zero_lt_one (zero_lt_one.trans_le hR), div_one]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 1) (hc.intervalIntegrable 1 R)
  have herror : (∫ u in (0 : ℝ)..R, gaussianMills ν u) -
      (1 / (2 * ν)) * Real.log R =
        (∫ u in (0 : ℝ)..1, gaussianMills ν u) + ∫ u in (1 : ℝ)..R, e u := by
    rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) hinv, hlog, ← hsplit]
    ring
  have hb : |∫ u in (1 : ℝ)..R, e u| ≤ ∫ u in Ioi (1 : ℝ), ‖e u‖ := by
    rw [intervalIntegral.integral_of_le hR, ← Real.norm_eq_abs]
    apply (norm_integral_le_integral_norm _).trans
    apply setIntegral_mono_set he.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
    exact Eventually.of_forall fun _ hu ↦ hu.1
  rw [herror]
  exact (abs_add_le _ _).trans (add_le_add le_rfl hb)

end
end MindFormal.A699Shared
