import Mathlib
set_option linter.style.header false
namespace MindFormal.GivenHistoryRecords
open scoped BigOperators

theorem routing_residual {C S : Type*} [Fintype C] [Fintype S] [DecidableEq C]
    (label : S → C) (weight : S → ℝ) (presence value : C → ℝ) :
    (∑ i, presence i * value i) - (∑ s, weight s * value (label s)) =
      ∑ i, (presence i - ∑ s, if label s = i then weight s else 0) * value i := by
  classical
  simp only [sub_mul,Finset.sum_sub_distrib]
  congr 1
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  simp [ite_mul]
end MindFormal.GivenHistoryRecords
