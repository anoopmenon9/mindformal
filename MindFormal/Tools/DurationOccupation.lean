import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
set_option linter.style.header false

namespace MindFormal.DurationOccupation
noncomputable section
open Set MeasureTheory
open scoped NNReal ENNReal

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The time window belonging to each realized nonnegative duration.
A stopping-time property is unnecessary for this measure construction. -/
def window (d : X → ℝ≥0) : Set (X × ℝ) := {p | 0 ≤ p.2 ∧ p.2 < d p.1}

/-- A measurable duration has a measurable time window in the product space. -/
theorem window_measurable {d : X → ℝ≥0} (hd : Measurable d) :
    MeasurableSet (window d) :=
  (measurableSet_le measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd (measurable_coe_nnreal_real.comp (hd.comp measurable_fst)))

/-- The actual mass of all realized time windows, before normalization. -/
def timeMeasure (μ : Measure X) (d : X → ℝ≥0) : Measure (X × ℝ) :=
  (μ.prod volume).restrict (window d)

/-- Expected duration, in extended nonnegative reals. -/
def mean (μ : Measure X) (d : X → ℝ≥0) : ℝ≥0∞ := ∫⁻ x, (d x : ℝ≥0∞) ∂μ

/-- The total time-window mass equals expected duration. -/
theorem timeMeasure_mass (μ : Measure X) {d : X → ℝ≥0} (hd : Measurable d) :
    timeMeasure μ d univ = mean μ d := by
  rw [timeMeasure, Measure.restrict_apply_univ, Measure.prod_apply (window_measurable hd)]
  change (∫⁻ x, volume (Ico 0 (d x : ℝ)) ∂μ) = mean μ d
  simp only [Real.volume_Ico, sub_zero, ENNReal.ofReal_coe_nnreal, mean]

/-- Normalized occupation obtained by reading a measurable state during
the realized time windows. This definition does not assert time invariance. -/
def occupation (μ : Measure X) (d : X → ℝ≥0) (state : X × ℝ → Y) : Measure Y :=
  (mean μ d)⁻¹ • (timeMeasure μ d).map state

/-- Positive finite expected duration normalizes occupation to probability.
No invariant entering measure or stationary path is assumed or concluded. -/
theorem occupation_probability (μ : Measure X) {d : X → ℝ≥0} (hd : Measurable d)
    {state : X × ℝ → Y} (hs : Measurable state)
    (hzero : mean μ d ≠ 0) (hfinite : mean μ d ≠ ∞) :
    IsProbabilityMeasure (occupation μ d state) := by
  constructor
  rw [occupation, Measure.smul_apply, Measure.map_apply hs MeasurableSet.univ,
    preimage_univ, timeMeasure_mass μ hd]
  exact ENNReal.inv_mul_cancel hzero hfinite

/-- Every nonnegative measurable state read has the expected integral
over its realized duration, divided by mean duration. The identity holds
even without normalization hypotheses; extended integrals may be infinite. -/
theorem occupation_lintegral (μ : Measure X) {d : X → ℝ≥0} (hd : Measurable d)
    {state : X × ℝ → Y} (hs : Measurable state) (f : Y → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ y, f y ∂occupation μ d state =
      (mean μ d)⁻¹ * ∫⁻ x, ∫⁻ t in Ico 0 (d x : ℝ), f (state (x, t)) ∂volume ∂μ := by
  rw [occupation, lintegral_smul_measure, lintegral_map hf hs]
  congr 1
  have hm : Measurable (fun p ↦ f (state p)) := hf.comp hs
  rw [timeMeasure, ← lintegral_indicator (window_measurable hd),
    lintegral_prod _ ((hm.indicator (window_measurable hd)).aemeasurable)]
  apply lintegral_congr
  intro x
  have he : (fun t ↦ (window d).indicator (fun p ↦ f (state p)) (x, t)) =
      (Ico 0 (d x : ℝ)).indicator (fun t ↦ f (state (x, t))) := rfl
  rw [he, lintegral_indicator measurableSet_Ico]

/-- A uniformly bounded duration under a probability entering law has
finite mean. Positivity is a separate, necessary normalization hold. -/
theorem mean_ne_top (μ : Measure X) [IsProbabilityMeasure μ] (d : X → ℝ≥0)
    (H : ℝ≥0) (hbound : ∀ x, d x ≤ H) : mean μ d ≠ ∞ := by
  apply ne_top_of_le_ne_top (ENNReal.coe_ne_top (r := H))
  calc
    mean μ d ≤ ∫⁻ _ : X, (H : ℝ≥0∞) ∂μ :=
      lintegral_mono (fun x ↦ ENNReal.coe_le_coe.mpr (hbound x))
    _ = H := by simp

end
end MindFormal.DurationOccupation
