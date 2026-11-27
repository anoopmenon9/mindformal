import Mathlib

set_option linter.style.header false

namespace MindFormal.CompanionSocial
noncomputable section
open Set MeasureTheory
open scoped NNReal ENNReal

/-- A nonnegative bounded measurable weight reads only the declared record. -/
structure RecordWeight (R : Type*) [MeasurableSpace R] where
  value : R → ℝ≥0
  measurable : Measurable value
  bound : ℝ≥0
  le_bound : ∀ x, value x ≤ bound

instance {R : Type*} [MeasurableSpace R] : CoeFun (RecordWeight R) (fun _ ↦ R → ℝ≥0) :=
  ⟨RecordWeight.value⟩

variable {R : Type*} [MeasurableSpace R]

def selectionMass (μ : Measure R) (w : RecordWeight R) : ℝ≥0∞ :=
  ∫⁻ x, (w x : ℝ≥0∞) ∂μ

def selected (μ : Measure R) (w : RecordWeight R) : Measure R :=
  (selectionMass μ w)⁻¹ • μ.withDensity (fun x ↦ (w x : ℝ≥0∞))

theorem selectionMass_finite (μ : Measure R) [IsProbabilityMeasure μ]
    (w : RecordWeight R) : selectionMass μ w ≠ ⊤ := by
  apply ne_top_of_le_ne_top (ENNReal.coe_ne_top : (w.bound : ℝ≥0∞) ≠ ⊤)
  calc
    selectionMass μ w ≤ ∫⁻ _ : R, (w.bound : ℝ≥0∞) ∂μ :=
      lintegral_mono fun x ↦ ENNReal.coe_le_coe.mpr (w.le_bound x)
    _ = (w.bound : ℝ≥0∞) := by simp

theorem selected_probability (μ : Measure R) [IsProbabilityMeasure μ]
    (w : RecordWeight R) (positive : selectionMass μ w ≠ 0) :
    IsProbabilityMeasure (selected μ w) := by
  constructor
  simp only [selected, Measure.smul_apply, smul_eq_mul,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact ENNReal.inv_mul_cancel positive (selectionMass_finite μ w)

theorem selected_equal (μ ν : Measure R) (equal : μ = ν) (w : RecordWeight R) :
    selected μ w = selected ν w := congrArg (fun η ↦ selected η w) equal

def iteratedSelection (μ : Measure R) (weights : List (RecordWeight R)) : Measure R :=
  weights.foldl selected μ

theorem iteratedSelection_equal (μ ν : Measure R) (equal : μ = ν)
    (weights : List (RecordWeight R)) :
    iteratedSelection μ weights = iteratedSelection ν weights :=
  congrArg (fun η ↦ iteratedSelection η weights) equal

/-- Every selection step must have positive normalizing mass. -/
def ValidSelection (μ : Measure R) : List (RecordWeight R) → Prop
  | [] => True
  | w :: ws => selectionMass μ w ≠ 0 ∧ ValidSelection (selected μ w) ws

theorem iteratedSelection_probability (μ : Measure R) [IsProbabilityMeasure μ]
    (ws : List (RecordWeight R)) (valid : ValidSelection μ ws) :
    IsProbabilityMeasure (iteratedSelection μ ws) := by
  induction ws generalizing μ with
  | nil => exact inferInstanceAs (IsProbabilityMeasure μ)
  | cons w ws ih =>
    have : IsProbabilityMeasure (selected μ w) := selected_probability μ w valid.1
    exact ih (selected μ w) valid.2

/-- The odds of the two normalized positive posterior masses. -/
theorem posterior_odds (a b likelihood : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hl : 0 < likelihood) :
    (a * likelihood / (a * likelihood + b * likelihood)) /
      (b * likelihood / (a * likelihood + b * likelihood)) = a / b := by
  have hd : a * likelihood + b * likelihood ≠ 0 :=
    ne_of_gt (add_pos (mul_pos ha hl) (mul_pos hb hl))
  field_simp

end
end MindFormal.CompanionSocial
