import Mathlib
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal
noncomputable section
open Set
open scoped BigOperators

/-- Finite sample means of recorded log times inherit separated positive
intervals. This makes no assertion about unbounded failure-time tails. -/
theorem finite_log_times {I : Type*} [DecidableEq I]
    (lower upper actual : I → ℝ) (dish peg : Finset I)
    (hd : dish.Nonempty) (hp : peg.Nonempty)
    (hpos : ∀ i ∈ dish ∪ peg,0 < lower i)
    (hbound : ∀ i ∈ dish ∪ peg,actual i ∈ Icc (lower i) (upper i))
    (hgap : (∑ i ∈ peg,Real.log (upper i))/(peg.card : ℝ) <
      (∑ i ∈ dish,Real.log (lower i))/(dish.card : ℝ)) :
    (∑ i ∈ peg,Real.log (actual i))/(peg.card : ℝ) <
      (∑ i ∈ dish,Real.log (actual i))/(dish.card : ℝ) := by
  have hd0 : 0 < (dish.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hd
  have hp0 : 0 < (peg.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hp
  have hlo : (∑ i ∈ dish,Real.log (lower i)) ≤ ∑ i ∈ dish,Real.log (actual i) := by
    apply Finset.sum_le_sum
    intro i hi
    exact Real.log_le_log (hpos i (Finset.mem_union_left _ hi))
      (hbound i (Finset.mem_union_left _ hi)).1
  have hhi : (∑ i ∈ peg,Real.log (actual i)) ≤ ∑ i ∈ peg,Real.log (upper i) := by
    apply Finset.sum_le_sum
    intro i hi
    have hm := Finset.mem_union_right dish hi
    exact Real.log_le_log ((hpos i hm).trans_le (hbound i hm).1) (hbound i hm).2
  exact (div_le_div_of_nonneg_right hhi hp0.le).trans_lt
    (hgap.trans_le (div_le_div_of_nonneg_right hlo hd0.le))

end
end MindFormal
