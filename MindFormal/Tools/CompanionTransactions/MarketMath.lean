import MindFormal.Tools.CompanionObservation.Preparation
import Mathlib.Probability.Kernel.Composition.Comp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

set_option linter.style.header false

namespace MindFormal.CompanionTransactions
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
attribute [local instance] Classical.propDecidable

/-- The supplied nonlinear acceptance comparison, with strict cutoff one. -/
def lotteryAcceptance (p : ℝ) : ℝ := if p < 1 then 1 else 0

/-- A genuine fair random price, rather than a comparison of two numbers. -/
def lotteryPrice (b : Bool) : ℝ := if b then 2 else 0

def fairPriceCoin : Measure Bool := CompanionObservation.preparationCoin (1 / 2)

instance : IsProbabilityMeasure fairPriceCoin :=
  CompanionObservation.preparationCoin_probability (by norm_num)

theorem fairPrice_integral (f : Bool → ℝ) :
    (∫ b, f b ∂fairPriceCoin) = (f false + f true) / 2 := by
  unfold fairPriceCoin CompanionObservation.preparationCoin
  rw [integral_add_measure, integral_smul_measure, integral_smul_measure]
  · simp
    norm_num [ENNReal.ofReal_div_of_pos]
    ring
  · exact (integrable_dirac (by finiteness)).smul_measure (by finiteness)
  · exact (integrable_dirac (by finiteness)).smul_measure (by finiteness)

theorem lottery_mean : (∫ b, lotteryPrice b ∂fairPriceCoin) = 1 := by
  rw [fairPrice_integral]
  norm_num [lotteryPrice]

theorem lottery_acceptance :
    lotteryAcceptance 1 = 0 ∧
      (∫ b, lotteryAcceptance (lotteryPrice b) ∂fairPriceCoin) = 1 / 2 ∧
      fairPriceCoin.real {b | lotteryAcceptance (lotteryPrice b) = 1} = 1 / 2 := by
  refine ⟨by norm_num [lotteryAcceptance], ?_, ?_⟩
  · rw [fairPrice_integral]
    norm_num [lotteryAcceptance, lotteryPrice]
  · have he : {b | lotteryAcceptance (lotteryPrice b) = 1} = ({false} : Set Bool) := by
      ext b
      cases b <;> norm_num [lotteryAcceptance, lotteryPrice]
    rw [he]
    have h := CompanionObservation.preparationCoin_false (ε := (1 / 2 : ℝ)) (by norm_num)
    norm_num at h
    exact h

/-- The accounting functional and improvement relation are supplied and
matched, as stipulated in the resource-certificate comparison. -/
theorem no_feasible_improvement {X : Type*} (cost : X → ℝ)
    (feasible improvement : Set X)
    (resources : ∀ x ∈ feasible, cost x ≤ 0)
    (strict : ∀ x ∈ improvement, 0 < cost x) :
    Disjoint feasible improvement := by
  rw [Set.disjoint_left]
  intro x hf hi
  exact (not_lt_of_ge (resources x hf)) (strict x hi)

/-- Necessary identification condition only. No blanket measurable
descent premise, nor a converse measurable-recovery assertion, is used. -/
theorem identified_constant_on_fibers {M P R V : Type*} [MeasurableSpace R]
    (law : P → M → Measure R) (allowed : Set P) (quantity : M → V)
    (recover : (P → Measure R) → V)
    (identifies : ∀ x, recover (fun p ↦ if p ∈ allowed then law p x else 0) = quantity x)
    (x y : M) (same : ∀ p ∈ allowed, law p x = law p y) :
    quantity x = quantity y := by
  rw [← identifies x, ← identifies y]
  congr 1
  funext p
  by_cases hp : p ∈ allowed
  · simp [hp, same p hp]
  · simp [hp]

/-- Equality of complete continuation laws is exactly equality on every
measurable future event. The separating event is constructed by extensionality. -/
theorem continuation_equal_iff {X : Type*} [MeasurableSpace X]
    (P Q : Measure X) : P = Q ↔ ∀ D, MeasurableSet D → P D = Q D := by
  constructor
  · rintro rfl
    simp
  · intro h
    exact Measure.ext h

theorem continuation_changed_iff {X : Type*} [MeasurableSpace X]
    (P Q : Measure X) : P ≠ Q ↔ ∃ D, MeasurableSet D ∧ P D ≠ Q D := by
  constructor
  · intro h
    by_contra hn
    push Not at hn
    exact h (Measure.ext hn)
  · rintro ⟨D, hD, h⟩ rfl
    exact h rfl

/-- Homogeneous full-state invariance implies invariance of every
measurable allocation read. The converse is not asserted. -/
theorem invariant_read {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Kernel X X) (μ : Measure X) (invariant : P ∘ₘ μ = μ) (read : X → Y) :
    (P ∘ₘ μ).map read = μ.map read := by rw [invariant]

end
end MindFormal.CompanionTransactions
