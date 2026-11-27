import MindFormal.Tools.A699Shared.GeometricPassage
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
attribute [local instance] Classical.propDecidable

theorem time_le_integer_tail_sum (t : ℝ≥0∞) :
    t ≤ ∑' n : ℕ, if (n : ℝ≥0∞) < t then 1 else 0 := by
  apply ENNReal.le_of_forall_nnreal_lt
  intro r hr
  calc
    (r : ℝ≥0∞) ≤ (⌈r⌉₊ : ℝ≥0∞) := by
      exact_mod_cast Nat.le_ceil r
    _ = ∑ n ∈ Finset.range ⌈r⌉₊, if (n : ℝ≥0∞) < t then 1 else 0 := by
      have hn (n : ℕ) (hn : n ∈ Finset.range ⌈r⌉₊) : (n : ℝ≥0∞) < t := by
        have hnr : (n : ℝ≥0) < r := Nat.lt_ceil.mp (Finset.mem_range.mp hn)
        exact (ENNReal.coe_lt_coe.mpr hnr).trans hr
      simp only [Finset.sum_congr rfl (fun n h ↦ ite_eq_left (hn n h)),
        Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    _ ≤ _ := ENNReal.sum_le_tsum _

/-- Any nonnegative, possibly infinite waiting time with measurable
integer survival events and a geometric tail has the explicit finite mean
bound. No integrability or almost-sure finiteness is assumed. This helper
also applies to stopped waits; the native adapter supplies the tail from
the original Brownian forcing trials. -/
theorem mean_le_of_geometric_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (τ : Ω → ℝ≥0∞) (hm : ∀ n : ℕ, MeasurableSet {ω | (n : ℝ≥0∞) < τ ω})
    {q : ℝ≥0∞} (hq : q < 1)
    (htail : ∀ n : ℕ, μ {ω | (n : ℝ≥0∞) < τ ω} ≤ q ^ n) :
    (∫⁻ ω, τ ω ∂μ) ≤ (1 - q)⁻¹ ∧ (∫⁻ ω, τ ω ∂μ) < ∞ := by
  let F : ℕ → Ω → ℝ≥0∞ := fun n ↦ {ω | (n : ℝ≥0∞) < τ ω}.indicator (fun _ ↦ 1)
  have hF (n : ℕ) : Measurable (F n) := measurable_const.indicator (hm n)
  have hle : (∫⁻ ω, τ ω ∂μ) ≤ (1 - q)⁻¹ := by
    calc
      _ ≤ ∫⁻ ω, ∑' n, F n ω ∂μ := lintegral_mono fun ω ↦ time_le_integer_tail_sum (τ ω)
      _ = ∑' n, ∫⁻ ω, F n ω ∂μ := lintegral_tsum fun n ↦ (hF n).aemeasurable
      _ = ∑' n : ℕ, μ {ω | (n : ℝ≥0∞) < τ ω} := by
        apply tsum_congr
        intro n
        simp [F, lintegral_indicator (hm n)]
      _ ≤ ∑' n : ℕ, q ^ n := ENNReal.tsum_le_tsum htail
      _ = _ := ENNReal.tsum_geometric q
  refine ⟨hle, hle.trans_lt ?_⟩
  exact ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hq)

end
end MindFormal.A699Shared
