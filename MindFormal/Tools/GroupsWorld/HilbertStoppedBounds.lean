import MindFormal.Tools.GroupsWorld.HilbertStoppedPaths
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! Stopped Picard bounds in the full Hilbert–Schmidt norm. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open ItoFiltration
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω I J : Type*} [mΩ : MeasurableSpace Ω] [Fintype I] [Countable J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

namespace HSLipschitzCoeff
variable {T : ℝ≥0} {τ : Ω → WithTop ℝ≥0}

def stopDist (τ : Ω → WithTop ℝ≥0) (X Y : Lp (I → ℝ) 2 (predMeasure ℱ μ T))
    (u : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ z in cutSet u, (stopSet τ).indicator (fun z ↦ ‖X z - Y z‖ₑ ^ 2) z
    ∂(predMeasure ℱ μ T)

omit [Countable J] [IsProbabilityMeasure μ] in
theorem cut_rateDiff_le (c c' : HSLipschitzCoeff ℱ I J)
    (X Y : Lp (I → ℝ) 2 (predMeasure ℱ μ T))
    (hagree : ∀ᵐ z ∂(predMeasure ℱ μ T), z ∈ stopSet τ →
      c.drift z (X z) = c'.drift z (X z)) (u : ℝ≥0) :
    (∫⁻ z in cutSet u, ‖(stopSet τ).indicator (rateDiff c c' X Y) z‖ₑ ^ 2
        ∂(predMeasure ℱ μ T))
      ≤ (c'.L : ℝ≥0∞) ^ 2 * stopDist τ X Y u := by
  rw [stopDist, ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_mono_ae (ae_restrict_of_ae ?_)
  filter_upwards [hagree] with z hz
  by_cases hzS : z ∈ stopSet τ
  · rw [indicator_of_mem hzS, indicator_of_mem hzS, rateDiff, hz hzS, ← mul_pow]
    exact pow_le_pow_left₀ bot_le
      (by simpa only [edist_eq_enorm_sub] using (c'.drift_lip z).edist_le_mul (X z) (Y z)) 2
  · simp only [indicator_of_notMem hzS, enorm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
    exact le_rfl

theorem cut_restrict_ampDiff_le (hS : MeasurableSet[ℱ.predictable] (stopSet τ))
    (c c' : HSLipschitzCoeff ℱ I J) (X Y : Lp (I → ℝ) 2 (predMeasure ℱ μ T))
    (hagree : ∀ᵐ z ∂(predMeasure ℱ μ T), z ∈ stopSet τ →
      c.amp z (X z) = c'.amp z (X z)) (u : ℝ≥0) :
    (∑ i, ∑' j, ∫⁻ z in cutSet u,
      ‖restrictRow T (stopSet τ) hS (c.ampRows X i - c'.ampRows Y i) j z‖ₑ ^ 2
        ∂(predMeasure ℱ μ T))
      ≤ (c'.L : ℝ≥0∞) ^ 2 * stopDist τ X Y u := by
  have he := hilbertLoading_restricted_sub_energy
    (fun z ↦ c.amp z (X z)) (fun z ↦ c'.amp z (Y z))
    (c.stronglyMeasurable_amp (Lp.stronglyMeasurable X).measurable)
    (c'.stronglyMeasurable_amp (Lp.stronglyMeasurable Y).measurable)
    (c.memLp_amp X) (c'.memLp_amp Y) (stopSet τ) hS u
  refine he.le.trans ?_
  rw [stopDist, ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_mono_ae (ae_restrict_of_ae ?_)
  filter_upwards [hagree] with z hz
  by_cases hzS : z ∈ stopSet τ
  · rw [indicator_of_mem hzS, indicator_of_mem hzS, hz hzS, ← mul_pow]
    exact pow_le_pow_left₀ bot_le
      (by simpa only [edist_eq_enorm_sub] using (c'.amp_lip z).edist_le_mul (X z) (Y z)) 2
  · simp only [indicator_of_notMem hzS, enorm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
    exact le_rfl

theorem lintegral_iSup_stopDiff_sq_le (hB : BrownianFiltration μ ℱ B)
    (hS : MeasurableSet[ℱ.predictable] (stopSet τ)) (c c' : HSLipschitzCoeff ℱ I J)
    (X Y : Lp (I → ℝ) 2 (predMeasure ℱ μ T))
    (hagree : ∀ᵐ z ∂(predMeasure ℱ μ T), z ∈ stopSet τ →
      c.drift z (X z) = c'.drift z (X z) ∧ c.amp z (X z) = c'.amp z (X z)) (u : ℝ≥0) :
    (∫⁻ ω, (⨆ r ≤ u, ‖stopDiff hB hS c c' X Y r ω‖ₑ) ^ 2 ∂μ)
      ≤ 2 * (c'.L : ℝ≥0∞) ^ 2 * (timeMeasure (Ioc 0 (min u T)) + 4)
        * stopDist τ X Y u := by
  have hd := cut_rateDiff_le c c' X Y
    (by filter_upwards [hagree] with z hz h using (hz h).1) u
  have ha := cut_restrict_ampDiff_le hS c c' X Y
    (by filter_upwards [hagree] with z hz h using (hz h).2) u
  refine (lintegral_iSup_stopDiff_sq hB hS c c' X Y u).trans ?_
  calc
    _ ≤ 2 * (timeMeasure (Ioc 0 (min u T)) * ((c'.L : ℝ≥0∞) ^ 2 * stopDist τ X Y u)
        + 4 * ((c'.L : ℝ≥0∞) ^ 2 * stopDist τ X Y u)) := by gcongr
    _ = _ := by ring

end HSLipschitzCoeff
end
end MindFormal.GroupsWorld
