import MindFormal.Tools.A617Judgment.EpisodeEulerMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
set_option linter.style.header false

/-! Cumulative integrals on a marked real clock are right-continuous.
Only integrability on every bounded past window is required. -/
namespace MindFormal.A617Judgment.Episodes.Euler
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
variable {M : Type*} [MeasurableSpace M]

theorem cumulative_right_of_integrable {μ : Measure (ℝ × M)} {f : ℝ × M → ℝ}
    (hf : Integrable f μ) : IsRightContinuous (fun t ↦ ∫ z in past t, f z ∂μ) := by
  intro t
  have hm (u : ℝ) : MeasurableSet (past (M := M) u) :=
    measurableSet_Iic.prod MeasurableSet.univ
  change Tendsto _ _ (𝓝 _)
  simp_rw [← integral_indicator (hm _)]
  apply tendsto_integral_filter_of_dominated_convergence (fun z ↦ ‖f z‖)
  · exact Filter.Eventually.of_forall fun u ↦
      hf.aestronglyMeasurable.indicator (measurableSet_Iic.prod MeasurableSet.univ)
  · exact Filter.Eventually.of_forall fun u ↦ Filter.Eventually.of_forall fun z ↦ by
      by_cases hz : z ∈ past u <;> simp [Set.indicator,hz]
  · exact hf.norm
  · apply Filter.Eventually.of_forall
    intro z
    by_cases hz : z.1 ≤ t
    · apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with u hu
      simp [past,hz,hz.trans hu.le]
    · apply tendsto_const_nhds.congr'
      filter_upwards [(eventually_lt_nhds (not_le.mp hz)).filter_mono nhdsWithin_le_nhds]
        with u hu
      simp [past,hz,not_le.mpr hu]

theorem cumulative_restrict_eq {μ : Measure (ℝ × M)} (f : ℝ × M → ℝ)
    {t T : ℝ} (ht : t ≤ T) :
    (∫ z in past t, f z ∂μ.restrict (past T)) = ∫ z in past t, f z ∂μ := by
  have hm : MeasurableSet (past (M := M) t) := measurableSet_Iic.prod MeasurableSet.univ
  have hs : past (M := M) t ⊆ past T := fun _ hz ↦ ⟨hz.1.trans ht,hz.2⟩
  rw [Measure.restrict_restrict hm,inter_eq_left.mpr hs]

theorem cumulative_right {μ : Measure (ℝ × M)} {f : ℝ × M → ℝ}
    (hf : ∀ T : ℝ, Integrable f (μ.restrict (past T))) :
    IsRightContinuous (fun t ↦ ∫ z in past t, f z ∂μ) := by
  intro t
  have hh := cumulative_right_of_integrable (hf (t+1)) t
  have he : (fun u ↦ ∫ z in past u, f z ∂μ.restrict (past (t+1))) =ᶠ[𝓝[>] t]
      (fun u ↦ ∫ z in past u, f z ∂μ) := by
    filter_upwards [(eventually_lt_nhds (show t < t+1 by linarith)).filter_mono
      nhdsWithin_le_nhds] with u hu
    exact cumulative_restrict_eq f hu.le
  change Tendsto _ _ (𝓝 _) at hh
  dsimp only at hh
  rw [cumulative_restrict_eq f (show t ≤ t+1 by linarith)] at hh
  exact hh.congr' he

end
end MindFormal.A617Judgment.Episodes.Euler
