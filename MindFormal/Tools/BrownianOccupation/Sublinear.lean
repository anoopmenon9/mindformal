import MindFormal.Tools.BrownianOccupation.Expectation
import MindFormal.Tools.BrownianOccupation.Asymptotics
set_option linter.style.header false

/-! Summing the proved Brownian expected zero errors at dyadic horizons
gives a sublinear error on a common event at all real horizons. -/

namespace MindFormal.BrownianOccupation
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem expected_dyadic_summable {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B μ)
    {θ : ℝ≥0} (hθ : 0 < θ) :
    (∑' n : ℕ, ∫⁻ ω, ENNReal.ofReal
      (zeroTime (fun t ↦ B t.toNNReal ω) θ (2 ^ n) / (2 ^ n)) ∂μ) ≠ ∞ := by
  let u : ℕ → ℝ := fun n ↦ (θ : ℝ) * (1 / 2 : ℝ) ^ n +
    2 * Real.sqrt θ * (Real.sqrt 2 / 2) ^ n
  have hu0 (n) : 0 ≤ u n := by dsimp [u]; positivity
  have hu : Summable u := by
    have hhalf : |(1 / 2 : ℝ)| < 1 := by norm_num
    have hsqrt : |Real.sqrt 2 / 2| < 1 := by
      rw [abs_of_nonneg (by positivity)]
      have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      have hpos := Real.sqrt_nonneg (2 : ℝ)
      nlinarith
    exact ((summable_geometric_of_abs_lt_one hhalf).mul_left (θ : ℝ)).add
      ((summable_geometric_of_abs_lt_one hsqrt).mul_left (2 * Real.sqrt θ))
  have hbound (n : ℕ) : (∫⁻ ω, ENNReal.ofReal
      (zeroTime (fun t ↦ B t.toNNReal ω) θ (2 ^ n) / (2 ^ n)) ∂μ) ≤ ENNReal.ofReal (u n) := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((integrable_zeroTime hB θ (by positivity : (0 : ℝ) ≤ 2 ^ n)).div_const _)
      (ae_of_all _ fun _ ↦ div_nonneg (duration_nonneg _ _) (by positivity)), integral_div]
    apply ENNReal.ofReal_le_ofReal
    have h := div_le_div_of_nonneg_right (integral_zeroTime_le hB hθ
      (by positivity : (0 : ℝ) ≤ 2 ^ n)) (by positivity : (0 : ℝ) ≤ 2 ^ n)
    have hsqrtPow (m : ℕ) : Real.sqrt ((2 : ℝ) ^ m) = Real.sqrt 2 ^ m := by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]
    have he : ((θ : ℝ) + 2 * Real.sqrt ((θ : ℝ) * 2 ^ n)) / 2 ^ n = u n := by
      rw [Real.sqrt_mul θ.coe_nonneg, hsqrtPow, add_div]
      dsimp [u]
      simp only [div_eq_mul_inv, inv_pow, mul_pow, one_mul]
      ring
    exact h.trans_eq he
  have hsum : (∑' n, ENNReal.ofReal (u n)) ≠ ∞ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hu0 hu]
    exact ENNReal.ofReal_ne_top
  exact ne_top_of_le_ne_top hsum (ENNReal.tsum_le_tsum hbound)

/-- With measurable continuous paths, the proved expected bound yields
an a.s. error `Zθ(H)/H → 0` at every real horizon. The dyadic summability
and the passage between dyadic times are both discharged here. -/
theorem ae_zeroTime_sublinear_of_continuous {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B μ)
    (hm : ∀ t, Measurable (B t)) (hc : ∀ ω, Continuous (fun t ↦ B t ω))
    {θ : ℝ≥0} (hθ : 0 < θ) :
    ∀ᵐ ω ∂μ, Tendsto (fun H : ℝ ↦ zeroTime (fun t ↦ B t.toNNReal ω) θ H / H) atTop (𝓝 0) := by
  apply ae_sublinear_of_summable_expected_dyadic
    (fun _ _ ↦ duration_nonneg _ _) (fun ω ↦ zeroTime_monotone _ _)
    (fun n ↦ measurable_zeroTime hm hc θ (2 ^ n))
  exact expected_dyadic_summable hB hθ

/-- The Brownian preceding-zero error is sublinear almost surely at
all real physical horizons for every fixed positive pause, on the
original realization with no extra representative assumptions. -/
theorem ae_zeroTime_sublinear {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B μ)
    {θ : ℝ≥0} (hθ : 0 < θ) :
    ∀ᵐ ω ∂μ, Tendsto (fun H : ℝ ↦ zeroTime (fun t ↦ B t.toNNReal ω) θ H / H) atTop (𝓝 0) := by
  have h := ae_zeroTime_sublinear_of_continuous hB.toIsPreBrownianReal.isBrownianReal_mk
    hB.toIsPreBrownianReal.measurable_mk hB.toIsPreBrownianReal.continuous_mk hθ
  filter_upwards [h, hB.mk_ae_forall_eq] with ω hω he
  simpa only [← he] using hω

end
end MindFormal.BrownianOccupation
