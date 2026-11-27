import MindFormal.Tools.DurationOccupation
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
set_option linter.style.header false

namespace MindFormal.DurationOccupation
noncomputable section
open Set MeasureTheory
open scoped NNReal ENNReal

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The signed occupation read is the expected time integral divided by
mean duration. Its absolute time integral must be finite; stationarity is
not used in this measure identity. -/
theorem occupation_integral (μ : Measure X) [SFinite μ]
    {d : X → ℝ≥0} (hd : Measurable d) {state : X × ℝ → Y}
    (hs : Measurable state) (f : Y → ℝ) (hf : Measurable f)
    (hi : Integrable (fun p ↦ f (state p)) (timeMeasure μ d)) :
    (∫ y, f y ∂occupation μ d state) =
      (mean μ d).toReal⁻¹ *
        ∫ x, ∫ t in Ico 0 (d x : ℝ), f (state (x,t)) ∂volume ∂μ := by
  rw [occupation, integral_smul_measure, ENNReal.toReal_inv,
    integral_map hs.aemeasurable hf.aestronglyMeasurable]
  change (mean μ d).toReal⁻¹ * _ = _
  congr 1
  rw [timeMeasure, ← integral_indicator (window_measurable hd)]
  have hi' : Integrable ((window d).indicator (fun p ↦ f (state p))) (μ.prod volume) :=
    (integrable_indicator_iff (window_measurable hd)).mpr hi
  rw [integral_prod _ hi']
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  change (∫ t, (Ico 0 (d x : ℝ)).indicator (fun t ↦ f (state (x,t))) t) = _
  exact integral_indicator measurableSet_Ico

end
end MindFormal.DurationOccupation
