import MindFormal.Tools.ReflectedProcess
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open MeasureTheory Filter ItoFiltration
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal

/-- An almost-everywhere original-row identity has time sections without
requiring the displayed comparison expression itself to be predictable.
This is a one-way consequence of trimming and Fubini, not a completion or
right-continuity assumption on the original filtration. -/
theorem original_row_sections {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [SFinite μ] {ℱ : Filtration ℝ≥0 mΩ}
    {H : ℝ≥0} {P : ℝ≥0 × Ω → Prop} (h : ∀ᵐ z ∂predMeasure ℱ μ H, P z) :
    ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasure.restrict (Set.Ioc 0 H), P (s, ω) := by
  have hp := ae_of_ae_trim ℱ.predictable_le_prod h
  have hs := Measure.measurePreserving_swap.quasiMeasurePreserving.ae hp
  exact Measure.ae_ae_of_ae_prod hs

end
end MindFormal.A699Shared
