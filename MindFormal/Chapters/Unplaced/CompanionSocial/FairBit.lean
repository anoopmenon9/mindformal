import MindTag
import MindFormal.Tools.CompanionSocial.FairBit
import MindFormal.Tools.CompanionObservation.Preparation

set_option linter.style.header false

namespace MindFormal.CompanionSocial
noncomputable section
open Set MeasureTheory
open scoped ENNReal

/-- 19.5.1: a supplied fair-bit record comparison. Two identical zero
forecasts agree everywhere and are wrong with probability one half. This
comparison asserts no native construction or exact decoder. -/
@[clause "19.5" 1]
theorem result_19_5_1 : ∃ μ : Measure Bool, ∃ f g : Bool → Bool,
    IsProbabilityMeasure μ ∧ Measurable f ∧ Measurable g ∧
    (∀ b, f b = g b) ∧ μ.real {b | f b ≠ b} = 1 / 2 ∧
    μ.real {b | g b ≠ b} = 1 / 2 := by
  let μ := CompanionObservation.preparationCoin (1 / 2)
  refine ⟨μ, fun _ ↦ false, fun _ ↦ false,
    CompanionObservation.preparationCoin_probability (by norm_num),
    measurable_const, measurable_const, fun _ ↦ rfl, ?_, ?_⟩ <;>
    change μ.real {b | false ≠ b} = 1 / 2
  all_goals
    have he : {b : Bool | false ≠ b} = {true} := by ext b; cases b <;> simp
    rw [he]
    exact CompanionObservation.preparationCoin_true (by norm_num)

variable {R : Type*} [MeasurableSpace R]

/-- 19.5.2: conditional fairness is given the COMPLETE deadline record
on its measurable nonreveal event. Every measurable binary predictor has
error at least p_H/2; positive p_H therefore excludes exact prediction. -/
@[clause "19.5" 2]
theorem result_19_5_2 (B : BitRecord R) (A : Set R) (hA : MeasurableSet A)
    (fair : ∀ᵐ r ∂B.recordLaw, r ∈ A → B.posterior r = 1 / 2) :
    ∀ d : R → Bool, Measurable d → B.recordLaw A / 2 ≤ binaryRisk B d :=
  binary_lower B A hA fair

/-- 19.5.3: the same complete-record conditional fairness gives p_H/4
for every measurable real estimator, including infinite-risk estimators. -/
@[clause "19.5" 3]
theorem result_19_5_3 (B : BitRecord R) (A : Set R) (hA : MeasurableSet A)
    (fair : ∀ᵐ r ∂B.recordLaw, r ∈ A → B.posterior r = 1 / 2) :
    ∀ a : R → ℝ, Measurable a → B.recordLaw A / 4 ≤ squareRisk B a :=
  square_lower B A hA fair

/-- 19.5.4: for the SUPPLIED exactly revealing record, construct the
Bayes binary decision and posterior mean and prove equality and optimality
for both losses. Exact reveal is the printed conditional-law premise. -/
@[clause "19.5" 4]
theorem result_19_5_4 (B : BitRecord R) (A : Set R) (hA : MeasurableSet A)
    (fair : ∀ᵐ r ∂B.recordLaw, r ∈ A → B.posterior r = 1 / 2)
    (revealed : ∀ᵐ r ∂B.recordLaw, r ∉ A → B.posterior r = 0 ∨ B.posterior r = 1) :
    ∃ d : R → Bool, ∃ a : R → ℝ,
      Measurable d ∧ Measurable a ∧
      binaryRisk B d = B.recordLaw A / 2 ∧ squareRisk B a = B.recordLaw A / 4 ∧
      (∀ e, Measurable e → binaryRisk B d ≤ binaryRisk B e) ∧
      (∀ e, Measurable e → squareRisk B a ≤ squareRisk B e) :=
  exact_reveal B A hA fair revealed

end
end MindFormal.CompanionSocial
