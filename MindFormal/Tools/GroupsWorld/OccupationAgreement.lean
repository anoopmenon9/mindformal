import MindFormal.Tools.GroupsWorld.OccupationCoverage
import MindFormal.Tools.StoppedNeighbourhood
set_option linter.style.header false

/-! On each occupation stop, all larger input caps equal the original
input almost everywhere in time. Isolated raw values remain unconstrained. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
open ItoFiltration
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω I : Type*} [mΩ : MeasurableSpace Ω] [Fintype I]
  {ℱ : Filtration ℝ≥0 mΩ}

theorem ae_input_le_on_occupationStop {u : ℝ≥0 → Ω → I → ℝ}
    (hu : Progressive ℱ u) (U H : ℝ≥0) (ω : Ω) :
    ∀ᵐ s ∂timeMeasure, s ∈ Ioc 0 H → (s : WithTop ℝ≥0) ≤ occupationStop u U ω →
      ‖u s ω‖ ≤ U := by
  have ht : (stopTime (occupationStop u U ω) H : WithTop ℝ≥0) ≤ occupationStop u U ω := by
    rw [coe_stopTime]
    exact min_le_right _ _
  filter_upwards [ae_input_le_of_le_occupationStop hu U ω ht] with s hs hsH hsτ
  apply hs
  refine ⟨hsH.1, ?_⟩
  apply WithTop.coe_le_coe.mp
  rw [coe_stopTime]
  exact le_min (WithTop.coe_le_coe.mpr hsH.2) hsτ

theorem ae_clamp_eq_on_occupationStop {u : ℝ≥0 → Ω → I → ℝ}
    (hu : Progressive ℱ u) {U V : ℝ≥0} (hUV : U ≤ V) (H : ℝ≥0) (ω : Ω) :
    ∀ᵐ s ∂timeMeasure, s ∈ Ioc 0 H → (s : WithTop ℝ≥0) ≤ occupationStop u U ω →
      clampBox V (u s ω) = u s ω := by
  filter_upwards [ae_input_le_on_occupationStop hu U H ω] with s hs hsH hsτ
  exact clampBox_of_mem (mem_closedBall_zero_iff.mpr ((hs hsH hsτ).trans hUV))

theorem ae_capped_predVersion_eq_on_occupationStop
    {u : ℝ≥0 → Ω → I → ℝ} (hu : Progressive ℱ u)
    {U V : ℝ≥0} (hUV : U ≤ V) (H : ℝ≥0) (ω : Ω) :
    ∀ᵐ s ∂timeMeasure, s ∈ Ioc 0 H → (s : WithTop ℝ≥0) ≤ occupationStop u U ω →
      boundedPredVersion U (fun t ω ↦ clampBox U (u t ω)) (s, ω) =
        boundedPredVersion V (fun t ω ↦ clampBox V (u t ω)) (s, ω) := by
  have hum := measurable_progressive_path hu
  have hU : ∀ t ω, ‖clampBox U (u t ω)‖ ≤ U := fun _ _ ↦
    mem_closedBall_zero_iff.mp (clampBox_mem U _)
  have hV : ∀ t ω, ‖clampBox V (u t ω)‖ ≤ V := fun _ _ ↦
    mem_closedBall_zero_iff.mp (clampBox_mem V _)
  filter_upwards [ae_boundedPredVersion_eq hU
      (fun ω ↦ (clampBox_lipschitz U).continuous.measurable.comp (hum ω)) ω,
    ae_boundedPredVersion_eq hV
      (fun ω ↦ (clampBox_lipschitz V).continuous.measurable.comp (hum ω)) ω,
    ae_clamp_eq_on_occupationStop hu le_rfl H ω,
    ae_clamp_eq_on_occupationStop hu hUV H ω] with s h1 h2 h3 h4 hsH hsτ
  exact h1.trans ((h3 hsH hsτ).trans ((h4 hsH hsτ).symm.trans h2.symm))

end
end MindFormal.GroupsWorld
