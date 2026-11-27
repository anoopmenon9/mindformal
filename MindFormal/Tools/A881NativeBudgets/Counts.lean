import MindFormal.Tools.A881NativeBudgets.Visits

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A881NativeBudgets
noncomputable section
open Set MeasureTheory
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- The same full activity test is used for both comparison and actual
usable counts. It is not a count of positive targets or native responses. -/
def usableCount {I : Type*} (memory : Finset I) (x : I → ℝ) (a : ℝ) : ℕ :=
  (memory.filter fun i ↦ a ≤ x i).card

theorem usable_count_brackets {I : Type*} (memory : Finset I) (x y error : I → ℝ)
    (a : ℝ) (bound : ∀ i ∈ memory, |x i - y i| ≤ error i) :
    (memory.filter fun i ↦ a + error i ≤ y i).card ≤ usableCount memory x a ∧
      usableCount memory x a ≤ (memory.filter fun i ↦ a - error i ≤ y i).card := by
  constructor
  · apply Finset.card_le_card
    intro i hi
    obtain ⟨him, hiy⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨him, by linarith [(abs_le.mp (bound i him)).1]⟩
  · apply Finset.card_le_card
    intro i hi
    obtain ⟨him, hix⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨him, by linarith [(abs_le.mp (bound i him)).2]⟩

theorem usable_count_strict_comparison {I : Type*} (memory : Finset I)
    (xL xH yL yH eL eH : I → ℝ) (a : ℝ)
    (hL : ∀ i ∈ memory, |xL i - yL i| ≤ eL i)
    (hH : ∀ i ∈ memory, |xH i - yH i| ≤ eH i)
    (hgap : (memory.filter fun i ↦ a - eL i ≤ yL i).card <
      (memory.filter fun i ↦ a + eH i ≤ yH i).card) :
    usableCount memory xL a < usableCount memory xH a :=
  (usable_count_brackets memory xL yL eL a hL).2.trans_lt
    (hgap.trans_le (usable_count_brackets memory xH yH eH a hH).1)

end
end MindFormal.A881NativeBudgets
