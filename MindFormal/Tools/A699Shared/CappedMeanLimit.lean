import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal ENNReal Topology

/-- A bounded nonnegative potential that vanishes once the stop has
occurred converts finite capped-time identities into the full mean.
Finiteness is derived by monotone convergence, not assumed. This analytic
adapter is applied below to the constructed OU identity and its potential. -/
theorem mean_from_capped_identities {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (τ : Ω → ℝ≥0∞) (hτ : Measurable τ) (c : ℕ → Ω → ℝ≥0)
    (hc : ∀ n, Measurable (c n)) (hcτ : ∀ n ω, (c n ω : ℝ≥0∞) = min (τ ω) n)
    (v : ℕ → Ω → ℝ) (hv : ∀ n, Measurable (v n))
    (hv0 : ∀ n ω, 0 ≤ v n ω) (D : ℝ) (hD : ∀ n ω, ‖v n ω‖ ≤ D)
    (hvτ : ∀ (n : ℕ) ω, τ ω ≤ n → v n ω = 0) (M : ℝ)
    (hid : ∀ n, (∫ ω, (c n ω : ℝ) ∂μ) + (∫ ω, v n ω ∂μ) = M) :
    (∫⁻ ω, τ ω ∂μ) = ENNReal.ofReal M ∧
      (∀ᵐ ω ∂μ, τ ω < ∞) ∧ Integrable (fun ω ↦ (τ ω).toReal) μ ∧
      (∫ ω, (τ ω).toReal ∂μ) = M := by
  have hcn (n : ℕ) (ω : Ω) : c n ω ≤ n := by
    apply ENNReal.coe_le_coe.mp
    rw [hcτ]
    exact min_le_right _ _
  have hci (n : ℕ) : Integrable (fun ω ↦ (c n ω : ℝ)) μ :=
    (integrable_const (n : ℝ)).mono'
      (NNReal.continuous_coe.measurable.comp (hc n)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (c n ω).coe_nonneg]
        exact_mod_cast hcn n ω)
  have hcv (n : ℕ) : (∫ ω, (c n ω : ℝ) ∂μ) ≤ M := by
    have hn := integral_nonneg (f := v n) (μ := μ) (hv0 n)
    linarith [hid n]
  have hsup (ω : Ω) : (⨆ n, (c n ω : ℝ≥0∞)) = τ ω := by
    simp_rw [hcτ]
    rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  have hmono : Monotone (fun n ω ↦ (c n ω : ℝ≥0∞)) := by
    intro n m hnm ω
    simp only [hcτ]
    exact min_le_min_left _ (by exact_mod_cast hnm)
  have hbound : (∫⁻ ω, τ ω ∂μ) ≤ ENNReal.ofReal M := by
    calc
      _ = ∫⁻ ω, ⨆ n, (c n ω : ℝ≥0∞) ∂μ := by simp only [hsup]
      _ = ⨆ n, ∫⁻ ω, (c n ω : ℝ≥0∞) ∂μ :=
        lintegral_iSup (fun n ↦ (hc n).coe_nnreal_ennreal) hmono
      _ ≤ _ := iSup_le fun n ↦ by
        rw [lintegral_coe_eq_integral _ (hci n)]
        exact ENNReal.ofReal_le_ofReal (hcv n)
  have hfinite : (∫⁻ ω, τ ω ∂μ) ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound
  have hτfinite : ∀ᵐ ω ∂μ, τ ω < ∞ := ae_lt_top hτ hfinite
  have hτi : Integrable (fun ω ↦ (τ ω).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top hτ.aemeasurable hfinite
  have hce (ω : Ω) (hω : τ ω < ∞) :
      ∀ᶠ n : ℕ in atTop, (c n ω : ℝ) = (τ ω).toReal := by
    obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hω.ne
    filter_upwards [eventually_ge_atTop N] with n hn
    have hle : τ ω ≤ n := hN.le.trans (by exact_mod_cast hn)
    have he := congrArg ENNReal.toReal (hcτ n ω)
    simpa only [min_eq_left hle, ENNReal.coe_toReal] using he
  have hct : Tendsto (fun n ↦ ∫ ω, (c n ω : ℝ) ∂μ) atTop
      (𝓝 (∫ ω, (τ ω).toReal ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun ω ↦ (τ ω).toReal)
      (fun n ↦ (hci n).aestronglyMeasurable) hτi
    · intro n
      filter_upwards [hτfinite] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg (c n ω).coe_nonneg]
      have hle : (c n ω : ℝ≥0∞) ≤ τ ω := by rw [hcτ]; exact min_le_left _ _
      exact ENNReal.toReal_mono hω.ne hle
    · filter_upwards [hτfinite] with ω hω
      exact tendsto_const_nhds.congr' ((hce ω hω).mono fun _ hn ↦ hn.symm)
  have hvt : Tendsto (fun n ↦ ∫ ω, v n ω ∂μ) atTop (𝓝 0) := by
    have ht := tendsto_integral_of_dominated_convergence (μ := μ) (fun _ : Ω ↦ D)
      (f := fun _ ↦ (0 : ℝ)) (fun n ↦ (hv n).aestronglyMeasurable) (integrable_const D)
      (fun n ↦ Eventually.of_forall (hD n)) ?_
    · simpa only [integral_zero] using ht
    · filter_upwards [hτfinite] with ω hω
      obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hω.ne
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop N] with n hn
      exact (hvτ n ω (hN.le.trans (by exact_mod_cast hn))).symm
  have he : (∫ ω, (τ ω).toReal ∂μ) = M := by
    have ht := hct.add hvt
    simp only [add_zero, hid] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  refine ⟨?_, hτfinite, hτi, he⟩
  rw [integral_toReal hτ.aemeasurable hτfinite] at he
  rw [← he, ENNReal.ofReal_toReal hfinite]

end
end MindFormal.A699Shared
