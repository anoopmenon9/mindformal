import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640SharedReports
open scoped BigOperators

def countPlusQ (ρ : ℚ) (m j : ℕ) : ℚ := (m.choose j:ℚ)*(1-ρ)^j*ρ^(m-j)
def countMinusQ (ρ : ℚ) (m j : ℕ) : ℚ := (m.choose j:ℚ)*ρ^j*(1-ρ)^(m-j)
def varianceQ (ρ : ℚ) (m : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (m+1),2*countPlusQ ρ m j*countMinusQ ρ m j/
    (countPlusQ ρ m j+countMinusQ ρ m j)
def conjunctionRiskQ (N k : ℕ) : ℚ :=
  (2*varianceQ (1/10) k+2*varianceQ (1/10) (N-k)-
    varianceQ (1/10) k*varianceQ (1/10) (N-k))/16

def roundedWithin (r : ℚ) (sixDigits : ℕ) : Prop :=
  |r-(sixDigits:ℚ)/1000000|≤1/2000000

def GroupTable (N : ℕ) (minimizers : Finset ℕ) (mixed uniform : ℕ) : Prop :=
  (∀ k:Fin (N+1),
    (∀ j:Fin (N+1),conjunctionRiskQ N k≤conjunctionRiskQ N j) ↔ k.val∈minimizers) ∧
  (∀ k∈minimizers,roundedWithin (conjunctionRiskQ N k) mixed) ∧
  roundedWithin (conjunctionRiskQ N 0) uniform

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
-- Exact rational normalization expands every composition and binomial cell.
theorem group_table_2 : GroupTable 2 {1} 81900 138720 := by
  norm_num [GroupTable,roundedWithin,Fin.forall_fin_succ,conjunctionRiskQ,varianceQ,countPlusQ,countMinusQ,Finset.sum_range_succ,Nat.choose]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
-- Exact rational normalization expands every composition and binomial cell.
theorem group_table_3 : GroupTable 3 {1,2} 67500 131325 := by
  norm_num [GroupTable,roundedWithin,Fin.forall_fin_succ,conjunctionRiskQ,varianceQ,countPlusQ,countMinusQ,Finset.sum_range_succ,Nat.choose]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
-- Exact rational normalization expands every composition and binomial cell.
theorem group_table_4 : GroupTable 4 {2} 51866 128952 := by
  norm_num [GroupTable,roundedWithin,Fin.forall_fin_succ,conjunctionRiskQ,varianceQ,countPlusQ,countMinusQ,Finset.sum_range_succ,Nat.choose]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
-- Exact rational normalization expands every composition and binomial cell.
theorem group_table_5 : GroupTable 5 {2,3} 38700 126937 := by
  norm_num [GroupTable,roundedWithin,Fin.forall_fin_succ,conjunctionRiskQ,varianceQ,countPlusQ,countMinusQ,Finset.sum_range_succ,Nat.choose]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
-- Exact rational normalization expands every composition and binomial cell.
theorem group_table_6 : GroupTable 6 {3} 24659 126225 := by
  norm_num [GroupTable,roundedWithin,Fin.forall_fin_succ,conjunctionRiskQ,varianceQ,countPlusQ,countMinusQ,Finset.sum_range_succ,Nat.choose]

theorem perfect_same_kind : (∀ m:ℕ,0<m → varianceQ 0 m=0) ∧ varianceQ 0 0=1 := by
  constructor
  · intro m hm
    unfold varianceQ
    apply Finset.sum_eq_zero
    intro j hj
    by_cases hj0 : j=0
    · subst j
      simp [countPlusQ,countMinusQ,Nat.ne_of_gt hm]
    · simp [countPlusQ,countMinusQ,hj0]
  · norm_num [varianceQ,countPlusQ,countMinusQ]

theorem imperfect_copies_improve : varianceQ (1/10) 3<varianceQ (1/10) 1 := by
  norm_num [GroupTable,roundedWithin,Fin.forall_fin_succ,conjunctionRiskQ,varianceQ,countPlusQ,countMinusQ,Finset.sum_range_succ,Nat.choose]

end MindFormal.A640SharedReports
