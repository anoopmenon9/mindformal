import MindFormal.Tools.A617Settling.PhaseStationary
import Mathlib.Probability.Kernel.Composition.Lemmas
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Phase averaging respects the actual decomposition's barycenter. -/
namespace MindFormal.A617Settling.FlowAverage
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
variable {S Q : Type*} [MeasurableSpace S] [MeasurableSpace Q]

def phaseKernel (F : ℝ≥0 → S → S) (κ : Kernel Q S) : Kernel Q S :=
  ((Kernel.const Q unitPhase) ×ₖ κ).map (fun p : ℝ × S ↦ F p.1.toNNReal p.2)

theorem phaseKernel_apply {F : ℝ≥0 → S → S}
    (hm : Measurable (fun p : ℝ≥0 × S ↦ F p.1 p.2))
    (κ : Kernel Q S) [IsSFiniteKernel κ] (y : Q) :
    phaseKernel F κ y = phaseLaw F (κ y) := by
  rw [phaseKernel, Kernel.map_apply _ (phase_map_measurable hm),
    Kernel.prod_apply, Kernel.const_apply]
  rfl

theorem phaseKernel_comp {F : ℝ≥0 → S → S}
    (hm : Measurable (fun p : ℝ≥0 × S ↦ F p.1 p.2))
    (κ : Kernel Q S) [IsSFiniteKernel κ] (m : Measure Q) [SFinite m] :
    phaseKernel F κ ∘ₘ m = phaseLaw F (κ ∘ₘ m) := by
  have hp : ((Kernel.const Q unitPhase) ×ₖ κ) ∘ₘ m = unitPhase.prod (κ ∘ₘ m) := by
    rw [Measure.comp_eq_comp_const_apply, Kernel.const_prod_comp, Kernel.comp_const]
    rw [Kernel.prod_const]
    rfl
  rw [phaseKernel, ← Measure.map_comp _ _ (phase_map_measurable hm), hp]
  rfl

theorem phaseLaw_eq_of_preserves [MeasurableSpace.CountablyGenerated S]
    {F : ℝ≥0 → S → S} {μ : Measure S} [IsProbabilityMeasure μ]
    (hm : Measurable (fun p : ℝ≥0 × S ↦ F p.1 p.2))
    (hi : ∀ t, MeasurePreserving (F t) μ μ) : phaseLaw F μ = μ := by
  have : IsProbabilityMeasure (phaseLaw F μ) := phaseLaw_probability hm
  apply ErgodicComponents.measure_eq_of_test_integrals S
  intro K
  let f := ErgodicComponents.test S K
  have hf := ErgodicComponents.test_measurable S K
  rw [phaseLaw_integral hm hf (ErgodicComponents.test_bound S K)]
  have he (t : ℝ) : (∫ x, f (F t.toNNReal x) ∂μ) = ∫ x, f x ∂μ := by
    calc
      _ = ∫ x, f x ∂μ.map (F t.toNNReal) :=
        (integral_map (hi t.toNNReal).measurable.aemeasurable hf.aestronglyMeasurable).symm
      _ = _ := by rw [(hi t.toNNReal).map_eq]
  change (∫ t in 0..1, ∫ x, f (F t.toNNReal x) ∂μ) = ∫ x, f x ∂μ
  simp_rw [he]
  simp

end
end MindFormal.A617Settling.FlowAverage
