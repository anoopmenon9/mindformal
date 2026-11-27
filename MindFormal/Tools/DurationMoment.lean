import MindFormal.Tools.DurationIntegral
set_option linter.style.header false

namespace MindFormal.DurationOccupation
noncomputable section
open Set MeasureTheory
open scoped NNReal ENNReal

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- An integrable occupation read gives its absolute time moment and
integrable expected time integral. This uses exactly the entry's moment
hold; measurability on the occupation follows from that hold. -/
theorem occupation_moment (μ : Measure X) [SFinite μ]
    {d : X → ℝ≥0} (hd : Measurable d) {state : X × ℝ → Y}
    (hs : Measurable state) (positive : mean μ d ≠ 0) (finite : mean μ d ≠ ∞)
    (f : Y → ℝ) (hi : Integrable f (occupation μ d state)) :
    Integrable (fun p ↦ f (state p)) (timeMeasure μ d) ∧
      Integrable (fun x ↦ ∫ t in Ico 0 (d x : ℝ), f (state (x,t)) ∂volume) μ ∧
      (∫ y, f y ∂occupation μ d state) = (mean μ d).toReal⁻¹ *
        ∫ x, ∫ t in Ico 0 (d x : ℝ), f (state (x,t)) ∂volume ∂μ := by
  have hi' : Integrable f ((timeMeasure μ d).map state) :=
    (integrable_smul_measure (ENNReal.inv_ne_zero.mpr finite)
      (ENNReal.inv_ne_top.mpr positive)).mp hi
  have ht : Integrable (fun p ↦ f (state p)) (timeMeasure μ d) :=
    (integrable_map_measure hi'.aestronglyMeasurable hs.aemeasurable).mp hi'
  have hiw : Integrable ((window d).indicator (fun p ↦ f (state p))) (μ.prod volume) :=
    (integrable_indicator_iff (window_measurable hd)).mpr ht
  have he (x : X) : (∫ t, (window d).indicator (fun p ↦ f (state p)) (x,t) ∂volume) =
      ∫ t in Ico 0 (d x : ℝ), f (state (x,t)) ∂volume := by
    change (∫ t, (Ico 0 (d x : ℝ)).indicator (fun t ↦ f (state (x,t))) t ∂volume) = _
    exact integral_indicator measurableSet_Ico
  refine ⟨ht, hiw.integral_prod_left.congr (Filter.Eventually.of_forall he), ?_⟩
  rw [occupation, integral_smul_measure, ENNReal.toReal_inv,
    integral_map hs.aemeasurable hi'.aestronglyMeasurable]
  congr 1
  rw [timeMeasure, ← integral_indicator (window_measurable hd), integral_prod _ hiw]
  exact integral_congr_ae (Filter.Eventually.of_forall he)

end
end MindFormal.DurationOccupation
