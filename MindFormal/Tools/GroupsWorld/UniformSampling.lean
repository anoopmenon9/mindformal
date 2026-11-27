import MindFormal.Tools.GroupsWorld.RowMaximal
set_option linter.style.header false

/-!
Measurability of the continuous running maximum and convergence at bounded
random times from S² convergence. The sampling estimate does not require
independence between the random time and the original process.
-/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

theorem runningMaxSq_aemeasurable {M : ℝ≥0 → Ω → ℝ}
    (hm : ∀ t, Measurable (M t))
    (hc : ∀ᵐ ω ∂μ, Continuous fun t ↦ M t ω) (T : ℝ≥0) :
    AEMeasurable (fun ω ↦ (⨆ t ≤ T, ‖M t ω‖ₑ) ^ 2) μ := by
  have hgrid : Measurable fun ω ↦ (⨆ q : ℚ, ‖M (rationalGridTime T q) ω‖ₑ) ^ 2 :=
    (Measurable.iSup fun q ↦ (hm (rationalGridTime T q)).enorm).pow_const 2
  apply hgrid.aemeasurable.congr
  filter_upwards [hc] with ω hω
  congr 1
  apply le_antisymm
  · exact iSup_le fun q ↦ le_iSup₂ (f := fun t (_ : t ≤ T) ↦ ‖M t ω‖ₑ)
      (rationalGridTime T q) (min_le_right _ _)
  · exact iSup₂_le fun t ht ↦ enorm_le_iSup_grid hω ht

/-- S² convergence controls any bounded random-time read on the same ground. -/
theorem tendstoInMeasure_sample_zero {K : Type*} {l : Filter K}
    {D : K → ℝ≥0 → Ω → ℝ} (hm : ∀ k t, Measurable (D k t))
    (hc : ∀ k, ∀ᵐ ω ∂μ, Continuous fun t ↦ D k t ω) (T : ℝ≥0)
    (hS2 : Tendsto (fun k ↦ ∫⁻ ω, (⨆ t ≤ T, ‖D k t ω‖ₑ) ^ 2 ∂μ) l (𝓝 0))
    (τ : Ω → ℝ≥0) (hτ : ∀ ω, τ ω ≤ T) :
    TendstoInMeasure μ (fun k ω ↦ D k (τ ω) ω) l (fun _ ↦ 0) := by
  rw [tendstoInMeasure_iff_enorm]
  intro ε hε hεtop
  simp only [sub_zero]
  have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero _ hε.ne'
  have hε2top : ε ^ 2 ≠ ∞ := ENNReal.pow_ne_top hεtop
  have hb : Tendsto (fun k ↦ (∫⁻ ω, (⨆ t ≤ T, ‖D k t ω‖ₑ) ^ 2 ∂μ) / ε ^ 2)
      l (𝓝 0) := by
    simpa only [ENNReal.zero_div] using ENNReal.Tendsto.div_const hS2 (Or.inr hε2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
    (fun _ ↦ bot_le) fun k ↦ ?_
  refine (measure_mono ?_).trans
    (meas_ge_le_lintegral_div (runningMaxSq_aemeasurable (hm k) (hc k) T) hε2 hε2top)
  intro ω hω
  exact (pow_le_pow_left₀ bot_le hω 2).trans
    (pow_le_pow_left₀ bot_le
      (le_iSup₂ (f := fun t (_ : t ≤ T) ↦ ‖D k t ω‖ₑ) (τ ω) (hτ ω)) 2)

end
end MindFormal.GroupsWorld
