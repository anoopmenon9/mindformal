import MindFormal.Tools.OwnNoiseToolkit.ACStieltjes
set_option linter.style.header false

/-! Locality in the continuous integrand for the genuine finite-variation
vector-measure integral. This permits simultaneous native stop removal. -/
namespace MindFormal.StieltjesParts
noncomputable section
open Set MeasureTheory
open scoped NNReal

theorem localIntegral_congr_right (H : ℝ≥0) (w : ℝ≥0 → ℝ) {g f : ℝ≥0 → ℝ}
    (h : EqOn g f (Icc 0 H)) : localIntegral H w g = localIntegral H w f := by
  classical
  by_cases hv : BoundedVariationOn w (Icc 0 H)
  · simp only [localIntegral, dite_eq_left hv, integral]
    exact VectorMeasure.setIntegral_congr_fun (fun t ht ↦ h ⟨ht.1.le, ht.2⟩)
  · simp only [localIntegral, dite_eq_right hv]

end
end MindFormal.StieltjesParts
