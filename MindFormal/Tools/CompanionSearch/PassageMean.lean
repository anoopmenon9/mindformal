/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Tools.CompanionSearch.PassageScale

/-! Positivity and strict target order of the explicit reflected passage mean. -/
namespace MindFormal.CompanionSearch
noncomputable section
open Set MeasureTheory A699Shared

theorem kernel_double_integral (ν χ T y : ℝ) :
    ouKernel ν χ T y = ∫ z in (0 : ℝ)..y,
      Real.exp (ν / χ ^ 2 * (y ^ 2 - z ^ 2 - 2 * T * (y - z))) := by
  unfold ouKernel ouScale ouMass
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro z _
  dsimp only
  rw [← Real.exp_add]
  congr 1
  ring

theorem passage_mean_positive {ν χ T α x : ℝ}
    (hχ : χ ≠ 0) (hx : 0 ≤ x) (ha : x < α) :
    0 < ouMeanPotential ν χ T α x := by
  have hk {y : ℝ} (hy : 0 < y) : 0 < ouKernel ν χ T y := by
    apply mul_pos (Real.exp_pos _)
    apply intervalIntegral.integral_pos hy (by fun_prop)
    · intro z _
      exact (Real.exp_pos _).le
    · exact ⟨0, ⟨le_rfl, hy.le⟩, Real.exp_pos _⟩
  unfold ouMeanPotential
  apply mul_pos (div_pos (by norm_num) (sq_pos_of_ne_zero hχ))
  apply intervalIntegral.integral_pos ha (ouKernel_continuous ν χ T).continuousOn
  · intro y hy
    exact (hk (lt_of_le_of_lt hx hy.1)).le
  · exact ⟨α, ⟨ha.le, le_rfl⟩, hk (hx.trans_lt ha)⟩

theorem kernel_strict_target {ν χ T S y : ℝ}
    (hν : 0 < ν) (hχ : χ ≠ 0) (hTS : T < S) (hy : 0 < y) :
    ouKernel ν χ S y < ouKernel ν χ T y := by
  rw [kernel_double_integral, kernel_double_integral]
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    hy (by fun_prop) (by fun_prop)
  · intro z hz
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ (div_nonneg hν.le (sq_nonneg χ))
    nlinarith [mul_nonneg (sub_nonneg.mpr hTS.le) (sub_nonneg.mpr hz.2)]
  · refine ⟨0, ⟨le_rfl, hy.le⟩, Real.exp_lt_exp.mpr ?_⟩
    apply mul_lt_mul_of_pos_left _ (div_pos hν (sq_pos_of_ne_zero hχ))
    nlinarith [mul_pos (sub_pos.mpr hTS) hy]

/-- The finite double integral is strictly decreasing in the held target,
at every nonnegative subthreshold start and every nonzero noise. This is
an order of evaluated waiting means, without a hazard or reset premise. -/
theorem passage_mean_strict_target {ν χ T S α x : ℝ}
    (hν : 0 < ν) (hχ : χ ≠ 0) (hTS : T < S)
    (hx : 0 ≤ x) (ha : x < α) :
    ouMeanPotential ν χ S α x < ouMeanPotential ν χ T α x := by
  unfold ouMeanPotential
  apply mul_lt_mul_of_pos_left _ (div_pos (by norm_num) (sq_pos_of_ne_zero hχ))
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt ha
    (ouKernel_continuous ν χ S).continuousOn (ouKernel_continuous ν χ T).continuousOn
  · intro y hy
    exact (kernel_strict_target hν hχ hTS (lt_of_le_of_lt hx hy.1)).le
  · exact ⟨α, ⟨ha.le, le_rfl⟩, kernel_strict_target hν hχ hTS (hx.trans_lt ha)⟩

end
end MindFormal.CompanionSearch
