import MindFormal.Tools.A699Shared.OUScaling
import MindFormal.Tools.A699Shared.OUMeanUpper
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory Filter Asymptotics
open scoped Topology

theorem gaussian_polynomial_vanish {C : ℝ} (hC : 0 < C) (n : ℕ) :
    Tendsto (fun q : ℝ ↦ q ^ n * Real.exp (-C * q ^ 2)) atTop (𝓝 0) := by
  have h := (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg hC (n : ℝ)).trans_tendsto
    (Real.tendsto_exp_atBot.comp
      ((tendsto_const_mul_atBot_of_neg (by norm_num : -(1 / 2 : ℝ) < 0)).2 tendsto_id))
  simpa only [Real.rpow_natCast, Function.comp_def, id_eq] using h

/-- The part below a fixed intermediate endpoint is exponentially
smaller than the absorbing-endpoint contribution. The bound includes
starts below the target and does not use an invalid Gaussian replacement. -/
theorem ouMeanPotential_remainder_tendsto {ν T α a x : ℝ} (hν : 0 < ν)
    (hTa : T ≤ a) (ha : a < α) (hx : 0 ≤ x) (hxa : x ≤ a) :
    Tendsto (fun q : ℝ ↦ ouMeanPotential ν q⁻¹ T a x * q *
      Real.exp (-(ν * q ^ 2 * (α - T) ^ 2))) atTop (𝓝 0) := by
  let C := ν * ((α - T) ^ 2 - (a - T) ^ 2)
  have hdiff : 0 < (α - T) ^ 2 - (a - T) ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr ha)
      (show 0 < α + a - 2 * T by linarith)]
  have hC : 0 < C := mul_pos hν hdiff
  have ht := (gaussian_polynomial_vanish hC 3).const_mul (2 * a ^ 2)
  simp only [mul_zero] at ht
  apply squeeze_zero' _ _ ht
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
    exact mul_nonneg (mul_nonneg (ouMeanPotential_nonneg ν q⁻¹ T a x hx hxa) hq.le)
      (Real.exp_pos _).le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
    have hb := ouMeanPotential_upper (ν := ν) (χ := q⁻¹) (T := T) hν.le hx hxa
    have he : Real.exp (ν * (a - T) ^ 2 / (q⁻¹) ^ 2) *
        Real.exp (-(ν * q ^ 2 * (α - T) ^ 2)) = Real.exp (-C * q ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      dsimp only [C]
      field_simp
      ring
    calc
      _ ≤ ((2 * a ^ 2 / (q⁻¹) ^ 2) * Real.exp (ν * (a - T) ^ 2 / (q⁻¹) ^ 2)) * q *
          Real.exp (-(ν * q ^ 2 * (α - T) ^ 2)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb hq.le) (Real.exp_pos _).le
      _ = (2 * a ^ 2) * (q ^ 3 *
          (Real.exp (ν * (a - T) ^ 2 / (q⁻¹) ^ 2) *
            Real.exp (-(ν * q ^ 2 * (α - T) ^ 2)))) := by field_simp
      _ = _ := by rw [he]

/-- The exact SI7 leading constant at inverse noise infinity, from every
fixed nonnegative start strictly below the absorbing level. The endpoint
Gaussian calculation and the exponentially small remainder cover the
whole SI5 integral, including the target-zero half-mass branch. -/
theorem ouMeanPotential_scaled_tendsto {ν T α x : ℝ} (hν : 0 < ν)
    (hT : 0 ≤ T) (hTα : T < α) (hx : 0 ≤ x) (hxα : x < α) :
    Tendsto (fun q : ℝ ↦ ouMeanPotential ν q⁻¹ T α x * q *
      Real.exp (-(ν * q ^ 2 * (α - T) ^ 2))) atTop
        (𝓝 (ouGaussianLimit ν T / (ν * (α - T)))) := by
  let a := (max T x + α) / 2
  have hma : max T x < a := by dsimp only [a]; linarith [max_lt hTα hxα]
  have ha : a < α := by dsimp only [a]; linarith [max_lt hTα hxα]
  have hTa : T ≤ a := (le_max_left _ _).trans hma.le
  have hxa : x ≤ a := (le_max_right _ _).trans hma.le
  have ht := (ouMeanPotential_endpoint_tendsto hν hT hTa ha).add
    (ouMeanPotential_remainder_tendsto hν hTa ha hx hxa)
  simp only [add_zero] at ht
  apply ht.congr
  intro q
  rw [ouMeanPotential_split ν q⁻¹ T α a x]
  ring

/-- SI7 in the original positive noise parameter. The coefficient is
evaluated as a full or half Gaussian mass; `ν * sqrt ν` is `ν^(3/2)`. -/
theorem ouMeanPotential_small_noise {ν T α x : ℝ} (hν : 0 < ν)
    (hT : 0 ≤ T) (hTα : T < α) (hx : 0 ≤ x) (hxα : x < α) :
    Tendsto (fun χ : ℝ ↦ ouMeanPotential ν χ T α x / χ *
      Real.exp (-(ν * (α - T) ^ 2 / χ ^ 2))) (𝓝[>] 0)
        (𝓝 (ouGaussianLimit ν T / (ν * (α - T)))) := by
  have ht := (ouMeanPotential_scaled_tendsto hν hT hTα hx hxα).comp
    (tendsto_inv_nhdsGT_zero : Tendsto (fun χ : ℝ ↦ χ⁻¹) (𝓝[>] 0) atTop)
  apply ht.congr
  intro χ
  simp only [Function.comp_apply, inv_inv, div_eq_mul_inv, inv_pow]
  congr 2
  ring

end
end MindFormal.A699Shared
