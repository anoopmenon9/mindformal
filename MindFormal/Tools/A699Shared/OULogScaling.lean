import MindFormal.Tools.A699Shared.GaussianMills
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory

theorem ouKernel_boundary_rescale {ν : ℝ} (hν : 0 < ν) (α q u : ℝ) (hq : q ≠ 0) :
    ouKernel ν q⁻¹ α (α - u / q) = q⁻¹ *
      (gaussianMills ν u - Real.exp (ν * u ^ 2) * gaussianTail ν (q * α)) := by
  have he : ν * (α - u / q - α) ^ 2 / (q⁻¹) ^ 2 = ν * u ^ 2 := by
    field_simp
    ring
  have hz : q * (α - u / q - α) = -u := by field_simp; ring
  have hg := integrable_exp_neg_mul_sq hν
  have ht := intervalIntegral.integral_Ioi_sub_Ioi' (a := u) (b := q * α)
    hg.integrableOn hg.integrableOn
  have hn := intervalIntegral.integral_comp_neg
    (f := fun v : ℝ ↦ Real.exp (-ν * v ^ 2)) (a := u) (b := q * α)
  simp only [neg_sq] at hn
  rw [ouKernel, ouScale, he, ouMass_inv_scale _ _ _ _ hq, hz, ← hn]
  dsimp only [gaussianMills, gaussianTail] at *
  rw [← ht]
  ring

/-- At the boundary `T = α`, the exact SI5 mean is an integrated Mills
ratio minus its finite lower-wall correction. Both terms retain the
physical zero floor and the actual starting state. -/
theorem ouMeanPotential_boundary_rescale {ν : ℝ} (hν : 0 < ν)
    (α x q : ℝ) (hq : q ≠ 0) :
    ouMeanPotential ν q⁻¹ α α x = 2 *
      ((∫ u in (0 : ℝ)..q * (α - x), gaussianMills ν u) -
        gaussianTail ν (q * α) *
          ∫ u in (0 : ℝ)..q * (α - x), Real.exp (ν * u ^ 2)) := by
  have hh := intervalIntegral.smul_integral_comp_sub_mul
    (f := ouKernel ν q⁻¹ α) (a := (0 : ℝ)) (b := q * (α - x)) q⁻¹ α
  have hl : α - q⁻¹ * (q * (α - x)) = x := by field_simp; ring
  simp only [smul_eq_mul, mul_zero, sub_zero, hl] at hh
  have hs (u : ℝ) : α - q⁻¹ * u = α - u / q := by ring
  simp only [hs, ouKernel_boundary_rescale hν α q _ hq] at hh
  rw [intervalIntegral.integral_const_mul] at hh
  have hc : Continuous (fun u : ℝ ↦ Real.exp (ν * u ^ 2) * gaussianTail ν (q * α)) := by
    fun_prop
  rw [intervalIntegral.integral_sub ((gaussianMills_continuous hν).intervalIntegrable _ _)
    (hc.intervalIntegrable _ _), intervalIntegral.integral_mul_const] at hh
  rw [ouMeanPotential, ← hh]
  field_simp

end
end MindFormal.A699Shared
