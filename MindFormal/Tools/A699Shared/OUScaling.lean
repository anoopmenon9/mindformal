import MindFormal.Tools.A699Shared.OULaplaceKernel
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory Filter
open scoped Topology

theorem ouKernel_endpoint_rescale (ν T α q u : ℝ) (hq : q ≠ 0) :
    ouKernel ν q⁻¹ T (α - u / q ^ 2) =
      (Real.exp (ν * q ^ 2 * (α - T) ^ 2) / q) *
        (Real.exp (-2 * ν * (α - T) * u + ν * u ^ 2 / q ^ 2) *
          ouGaussianWindow ν T (α - T) q u) := by
  have he : ν * (α - u / q ^ 2 - T) ^ 2 / (q⁻¹) ^ 2 =
      ν * q ^ 2 * (α - T) ^ 2 + (-2 * ν * (α - T) * u + ν * u ^ 2 / q ^ 2) := by
    field_simp
    ring
  have hu : q * (α - u / q ^ 2 - T) = q * (α - T) - u / q := by
    field_simp
    ring
  rw [ouKernel, ouScale, he, Real.exp_add, ouMass_inv_scale _ _ _ _ hq, hu]
  dsimp only [ouGaussianWindow]
  ring

/-- Exact endpoint substitution in the explicit mean potential. The
rescaling is an equality at each nonzero noise, before any limiting step. -/
theorem ouMeanPotential_endpoint_rescale (ν T α a q : ℝ) (ha : a ≤ α) (hq : q ≠ 0) :
    ouMeanPotential ν q⁻¹ T α a =
      (2 / q) * Real.exp (ν * q ^ 2 * (α - T) ^ 2) *
        ∫ u, ouEndpointKernel ν T α a q u := by
  have hh := intervalIntegral.smul_integral_comp_sub_mul
    (f := ouKernel ν q⁻¹ T) (a := (0 : ℝ)) (b := q ^ 2 * (α - a)) (q ^ 2)⁻¹ α
  have hl : α - (q ^ 2)⁻¹ * (q ^ 2 * (α - a)) = a := by field_simp; ring
  simp only [smul_eq_mul, mul_zero, sub_zero, hl] at hh
  have hs (u : ℝ) : α - (q ^ 2)⁻¹ * u = α - u / q ^ 2 := by ring
  simp only [hs, ouKernel_endpoint_rescale ν T α q _ hq] at hh
  rw [intervalIntegral.integral_const_mul] at hh
  have hi : (∫ u, ouEndpointKernel ν T α a q u) =
      ∫ u in (0 : ℝ)..q ^ 2 * (α - a),
        Real.exp (-2 * ν * (α - T) * u + ν * u ^ 2 / q ^ 2) *
          ouGaussianWindow ν T (α - T) q u := by
    simp only [ouEndpointKernel]
    rw [integral_indicator measurableSet_Icc,
      integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le
        (mul_nonneg (sq_nonneg q) (sub_nonneg.mpr ha))]
  rw [ouMeanPotential, ← hh, ← hi]
  field_simp

/-- Evaluated Laplace limit of the endpoint part of SI5. The whole
starting interval is recovered by a separately bounded remainder. -/
theorem ouMeanPotential_endpoint_tendsto {ν T α a : ℝ} (hν : 0 < ν) (hT : 0 ≤ T)
    (hTa : T ≤ a) (ha : a < α) :
    Tendsto (fun q : ℝ ↦ ouMeanPotential ν q⁻¹ T α a * q *
      Real.exp (-(ν * q ^ 2 * (α - T) ^ 2))) atTop
        (𝓝 (ouGaussianLimit ν T / (ν * (α - T)))) := by
  have ht := (ouEndpointIntegral_tendsto hν hT hTa ha).const_mul 2
  rw [ouEndpointLimit_integral hν (hTa.trans_lt ha)] at ht
  have he : 2 * (ouGaussianLimit ν T / (2 * ν * (α - T))) =
      ouGaussianLimit ν T / (ν * (α - T)) := by field_simp
  rw [he] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
  rw [ouMeanPotential_endpoint_rescale ν T α a q ha.le hq.ne']
  have hexp := Real.exp_add (ν * q ^ 2 * (α - T) ^ 2) (-(ν * q ^ 2 * (α - T) ^ 2))
  rw [add_neg_cancel, Real.exp_zero] at hexp
  calc
    2 * (∫ u, ouEndpointKernel ν T α a q u) =
        2 * (∫ u, ouEndpointKernel ν T α a q u) *
          (Real.exp (ν * q ^ 2 * (α - T) ^ 2) *
            Real.exp (-(ν * q ^ 2 * (α - T) ^ 2))) := by rw [← hexp, mul_one]
    _ = _ := by field_simp

end
end MindFormal.A699Shared
