import MindFormal.Tools.A699Shared.CalibratedLength
import Mathlib.MeasureTheory.Integral.DominatedConvergence
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set Filter Topology MeasureTheory

/-- The explicit inverse-sine chart has the ordinary constant-amplitude
Brownian limit as ν decreases to zero. A positive clamped variance is used
only inside the continuity proof and is proved equal to the printed
variance on the whole integration interval for all sufficiently small ν. -/
theorem calibrated_transform_zero_rate {χ T x : ℝ}
    (hχ : 0 < χ) (hT : 0 ≤ T) (hx : 0 ≤ x) :
    Tendsto (fun ν : ℝ ↦ calibratedTransform ν χ T x) (𝓝[>] 0) (𝓝 (x / χ)) := by
  have hm : 0 < χ ^ 2 / 2 := by positivity
  let f := fun ν s : ℝ ↦ 1 / Real.sqrt (max (χ ^ 2 / 2) (calibratedVariance ν χ T s))
  have hf : Continuous f.uncurry := by
    apply continuous_const.div
    · unfold calibratedVariance
      fun_prop
    · intro z
      exact ne_of_gt (Real.sqrt_pos.2 (hm.trans_le (le_max_left _ _)))
  have hi : Tendsto (fun ν : ℝ ↦ ∫ s in (0 : ℝ)..x, f ν s)
      (𝓝[>] 0) (𝓝 (∫ s in (0 : ℝ)..x, f 0 s)) :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) hf 0 x).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hzero : (∫ s in (0 : ℝ)..x, f 0 s) = x / χ := by
    have he (s : ℝ) : f 0 s = 1 / χ := by
      dsimp only [f, calibratedVariance]
      simp only [mul_zero, zero_mul, add_zero, sub_zero,
        max_eq_right (by nlinarith [sq_nonneg χ] : χ ^ 2 / 2 ≤ χ ^ 2), Real.sqrt_sq_eq_abs,
        abs_of_pos hχ]
    simp only [he, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one_div]
  rw [hzero] at hi
  apply hi.congr'
  have hmcont : Continuous (fun ν : ℝ ↦ χ ^ 2 - 2 * ν * x ^ 2) := by fun_prop
  have hstart : χ ^ 2 / 2 < χ ^ 2 - 2 * (0 : ℝ) * x ^ 2 := by nlinarith [sq_pos_of_pos hχ]
  have he : ∀ᶠ ν : ℝ in 𝓝 0, χ ^ 2 / 2 < χ ^ 2 - 2 * ν * x ^ 2 :=
    hmcont.continuousAt.eventually (Ioi_mem_nhds hstart)
  filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with ν hνm hν
  have hνp : 0 < ν := hν
  have hcal : Real.sqrt (2 * ν) * x < χ := by
    apply (sq_lt_sq₀ (by positivity : 0 ≤ Real.sqrt (2 * ν) * x) hχ.le).mp
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * ν)]
    nlinarith
  rw [calibrated_transform_integral hνp hx hcal hT ⟨hx, le_rfl⟩]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le hx] at hs
  have hb := (calibrated_variance_bounds (χ := χ) hνp.le hx hT le_rfl hs.1).1
  rw [min_eq_left hs.2] at hb
  exact congrArg (fun q : ℝ ↦ 1 / Real.sqrt q) (max_eq_right (hνm.le.trans hb))

/-- The absorbing length has the matching constant-amplitude limit. -/
theorem calibrated_length_zero_rate {χ T α : ℝ}
    (hχ : 0 < χ) (hT : 0 ≤ T) (hα : 0 ≤ α) :
    Tendsto (fun ν : ℝ ↦ calibratedLength ν χ T α) (𝓝[>] 0) (𝓝 (α / χ)) :=
  calibrated_transform_zero_rate hχ hT hα

/-- Each displayed mixed-boundary eigenvalue tends to its ordinary
constant-amplitude reflected-Brownian value, with the same physical α. -/
theorem calibrated_eigenvalue_zero_rate {χ T α : ℝ}
    (hχ : 0 < χ) (hT : 0 ≤ T) (hα : 0 < α) (j : ℕ) :
    Tendsto (fun ν : ℝ ↦ Real.pi ^ 2 * (2 * (j : ℝ) + 1) ^ 2 /
      (8 * calibratedLength ν χ T α ^ 2)) (𝓝[>] 0)
      (𝓝 (Real.pi ^ 2 * (2 * (j : ℝ) + 1) ^ 2 / (8 * (α / χ) ^ 2))) :=
  tendsto_const_nhds.div (tendsto_const_nhds.mul
    ((calibrated_length_zero_rate hχ hT hα.le).pow 2)) (by positivity)

end
end MindFormal.A699Shared
