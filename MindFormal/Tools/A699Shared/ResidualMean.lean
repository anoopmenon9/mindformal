import MindFormal.Tools.A699Shared.WaitMean
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
attribute [local instance] Classical.propDecidable

theorem time_le_cap_add_tail (t : ℝ≥0∞) (H Δ : ℝ≥0) (hΔ : 0 < Δ) :
    t ≤ min t H + (Δ : ℝ≥0∞) * ∑' n : ℕ,
      if ((H + n * Δ : ℝ≥0) : ℝ≥0∞) < t then 1 else 0 := by
  have h0 : (Δ : ℝ≥0∞) ≠ 0 := by exact_mod_cast hΔ.ne'
  have he (n : ℕ) : (n : ℝ≥0∞) < (t - H) / Δ ↔
      ((H + n * Δ : ℝ≥0) : ℝ≥0∞) < t := by
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl h0) (Or.inl ENNReal.coe_ne_top),
      lt_tsub_iff_right]
    simp only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_natCast, add_comm]
  calc
    t = min t H + (t - H) := (tsub_add_min (a := t) (b := (H : ℝ≥0∞))).symm.trans (add_comm _ _)
    _ = min t H + (Δ : ℝ≥0∞) * ((t - H) / Δ) := by
      rw [ENNReal.mul_div_cancel h0 ENNReal.coe_ne_top]
    _ ≤ min t H + (Δ : ℝ≥0∞) * ∑' n : ℕ,
        if (n : ℝ≥0∞) < (t - H) / Δ then 1 else 0 := by
      gcongr
      exact time_le_integer_tail_sum _
    _ = _ := by simp_rw [he]

/-- A geometric residual tail gives the sharp block-length-over-success
bound after any finite horizon. The waiting time may initially be infinite;
finiteness of its mean is a conclusion. The first term is the actual
truncated mean, so any certified finite-horizon survival enclosure can be
substituted without extending that enclosure beyond its stated horizon. -/
theorem mean_le_cap_add_geometric {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (τ : Ω → ℝ≥0∞) (hm : Measurable τ)
    (H Δ : ℝ≥0) (hΔ : 0 < Δ) {p q : ℝ≥0∞} (hp : p ≠ ∞) (hq : q < 1)
    (htail : ∀ n : ℕ, μ {ω | ((H + n * Δ : ℝ≥0) : ℝ≥0∞) < τ ω} ≤ p * q ^ n) :
    (∫⁻ ω, τ ω ∂μ) ≤ (∫⁻ ω, min (τ ω) H ∂μ) + p * Δ / (1 - q) ∧
      (∫⁻ ω, τ ω ∂μ) < ∞ := by
  let F : ℕ → Ω → ℝ≥0∞ := fun n ↦
    {ω | ((H + n * Δ : ℝ≥0) : ℝ≥0∞) < τ ω}.indicator (fun _ ↦ 1)
  have hs (n : ℕ) : MeasurableSet {ω | ((H + n * Δ : ℝ≥0) : ℝ≥0∞) < τ ω} :=
    measurableSet_lt measurable_const hm
  have hF (n : ℕ) : Measurable (F n) := measurable_const.indicator (hs n)
  have hle : (∫⁻ ω, τ ω ∂μ) ≤ (∫⁻ ω, min (τ ω) H ∂μ) + p * Δ / (1 - q) := by
    calc
      _ ≤ ∫⁻ ω, min (τ ω) H + (Δ : ℝ≥0∞) * ∑' n, F n ω ∂μ :=
        lintegral_mono fun ω ↦ time_le_cap_add_tail (τ ω) H Δ hΔ
      _ = (∫⁻ ω, min (τ ω) H ∂μ) +
          (Δ : ℝ≥0∞) * ∑' n : ℕ, μ {ω | ((H + n * Δ : ℝ≥0) : ℝ≥0∞) < τ ω} := by
        rw [lintegral_add_left (hm.min measurable_const),
          lintegral_const_mul _ (Measurable.tsum hF),
          lintegral_tsum (fun n ↦ (hF n).aemeasurable)]
        congr 2
        apply tsum_congr
        intro n
        dsimp only [F]
        rw [lintegral_indicator (hs n)]
        simp
      _ ≤ (∫⁻ ω, min (τ ω) H ∂μ) + (Δ : ℝ≥0∞) * ∑' n : ℕ, p * q ^ n := by
        gcongr
        exact htail _
      _ = _ := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, div_eq_mul_inv]
        congr 1
        ac_rfl
  refine ⟨hle, hle.trans_lt (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)⟩
  · exact (lintegral_mono (fun ω ↦ min_le_right (τ ω) (H : ℝ≥0∞))).trans_lt
      (by simp)
  · exact ENNReal.mul_lt_top (ENNReal.mul_lt_top hp.lt_top ENNReal.coe_lt_top)
      (ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hq))

end
end MindFormal.A699Shared
