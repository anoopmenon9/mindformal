import MindTag
import MindFormal.Tools.CompanionSocial.Selection
import MindFormal.Chapters.Ch14.ObservedQuotient

set_option linter.style.header false

namespace MindFormal.CompanionSocial
noncomputable section
open Set MeasureTheory
open scoped ENNReal

variable {M P R : Type*} [MeasurableSpace R]

/-- 19.7.1: `law` is the complete fixed-instrument record, and `allowed`
includes the adaptive/stopped experiments being tested. The weight reads
only that record. Positive normalizing mass is required even for rare
publication/survival events. Both selected laws are probabilities and their
likelihood ratio is one almost everywhere. -/
@[clause "19.7" 1]
theorem result_19_7_1 (law : P → M → Measure R)
    [∀ p m, IsProbabilityMeasure (law p m)] (allowed : Set P) (x y : M)
    (same : ObservedQuotient.equivalent law allowed x y)
    (weight : P → RecordWeight R)
    (positive : ∀ p ∈ allowed, selectionMass (law p x) (weight p) ≠ 0) :
    ∀ p ∈ allowed,
      IsProbabilityMeasure (selected (law p x) (weight p)) ∧
      selected (law p x) (weight p) = selected (law p y) (weight p) ∧
      (selected (law p x) (weight p)).rnDeriv (selected (law p y) (weight p))
        =ᵐ[selected (law p y) (weight p)] fun _ ↦ 1 := by
  intro p hp
  have h := selected_equal _ _ (same p hp) (weight p)
  have prob := selected_probability (law p x) (weight p) (positive p hp)
  refine ⟨prob, h, ?_⟩
  rw [← h]
  have : IsProbabilityMeasure (selected (law p x) (weight p)) := prob
  exact Measure.rnDeriv_self _

/-- 19.7.2: any finite iteration of admissible bounded measurable
record-only selections leaves equal complete controlled laws equal,
including their likelihood ratios. -/
@[clause "19.7" 2]
theorem result_19_7_2 (law : P → M → Measure R)
    [∀ p m, IsProbabilityMeasure (law p m)] (allowed : Set P) (x y : M)
    (same : ObservedQuotient.equivalent law allowed x y)
    (weights : P → List (RecordWeight R))
    (valid : ∀ p ∈ allowed, ValidSelection (law p x) (weights p)) :
    ∀ p ∈ allowed,
      IsProbabilityMeasure (iteratedSelection (law p x) (weights p)) ∧
      iteratedSelection (law p x) (weights p) = iteratedSelection (law p y) (weights p) ∧
      (iteratedSelection (law p x) (weights p)).rnDeriv
          (iteratedSelection (law p y) (weights p))
        =ᵐ[iteratedSelection (law p y) (weights p)] fun _ ↦ 1 := by
  intro p hp
  have h := iteratedSelection_equal _ _ (same p hp) (weights p)
  have prob := iteratedSelection_probability (law p x) (weights p) (valid p hp)
  refine ⟨prob, h, ?_⟩
  rw [← h]
  have : IsProbabilityMeasure (iteratedSelection (law p x) (weights p)) := prob
  exact Measure.rnDeriv_self _

/-- 19.7.3: the actual selection probabilities are equal in the fiber;
normalizing the two positive prior masses and taking their posterior odds
therefore returns the prior odds. -/
@[clause "19.7" 3]
theorem result_19_7_3 (law : P → M → Measure R)
    [∀ p m, IsProbabilityMeasure (law p m)] (allowed : Set P) (x y : M)
    (same : ObservedQuotient.equivalent law allowed x y)
    (weight : P → RecordWeight R)
    (positive : ∀ p ∈ allowed, selectionMass (law p x) (weight p) ≠ 0)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∀ p ∈ allowed,
      let Lx := (selectionMass (law p x) (weight p)).toReal
      let Ly := (selectionMass (law p y) (weight p)).toReal
      (a * Lx / (a * Lx + b * Ly)) / (b * Ly / (a * Lx + b * Ly)) = a / b := by
  intro p hp
  dsimp only
  rw [← same p hp]
  exact posterior_odds a b _ ha hb
    (ENNReal.toReal_pos (positive p hp) (selectionMass_finite _ _))

end
end MindFormal.CompanionSocial
