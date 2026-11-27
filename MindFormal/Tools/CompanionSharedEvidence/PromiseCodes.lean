import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.CompanionSharedEvidence
noncomputable section
open scoped BigOperators

/-- Sufficiency is equality of every tested conditional response family
on each code fiber, rather than equality of past average payments. -/
def CodeSufficient {H C D : Type*} (code : H → C) (response : H → D → ℝ) : Prop :=
  ∀ h h', code h = code h' → response h = response h'

theorem deterministic_code_card {H C D : Type*} [Fintype H] [Fintype C]
    (code : H → C) (response : H → D → ℝ) (different : Function.Injective response)
    (sufficient : CodeSufficient code response) : Fintype.card H ≤ Fintype.card C :=
  Fintype.card_le_of_injective code (fun h h' equal ↦ different (sufficient h h' equal))

theorem deterministic_code_bits {H D : Type*} [Fintype H] (bits : ℕ)
    (code : H → Fin bits → Bool) (response : H → D → ℝ)
    (different : Function.Injective response) (sufficient : CodeSufficient code response) :
    Fintype.card H ≤ 2^bits ∧ Nat.clog 2 (Fintype.card H) ≤ bits := by
  have h := deterministic_code_card code response different sufficient
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
  exact ⟨h,(Nat.clog_le_iff_le_pow (by norm_num)).mpr h⟩

theorem randomized_code_rank {H C D : Type*} [Finite H] [Fintype C] [Fintype D]
    (response : Matrix H D ℝ) (A : Matrix H C ℝ) (B : Matrix C D ℝ)
    (conditional : ∀ h d, response h d = ∑ c, A h c*B c d) :
    response = A*B ∧ response.rank ≤ Fintype.card C := by
  have he : response = A*B := by ext h d; exact conditional h d
  exact ⟨he,he ▸ (Matrix.rank_mul_le_left A B).trans A.rank_le_card_width⟩

/-- Strict diagonal dominance survives a complete entrywise probability
error. The N factor pays the diagonal and every off-diagonal entry once. -/
theorem robust_response_rank {I : Type*} [Fintype I] [DecidableEq I]
    (reference actual : Matrix I I ℝ) (γ ε : ℝ)
    (nonnegative : ∀ i j, 0 ≤ reference i j) (_hε : 0 ≤ ε)
    (gap : ∀ i, γ ≤ reference i i-∑ j ∈ Finset.univ.erase i, reference i j)
    (error : ∀ i j, |actual i j-reference i j| ≤ ε)
    (margin : (Fintype.card I : ℝ)*ε < γ) : actual.rank = Fintype.card I := by
  apply Matrix.rank_of_det_ne_zero
  apply det_ne_zero_of_sum_row_lt_diag
  intro i
  have entry (j : I) : |actual i j| ≤ reference i j+ε := by
    have ht := abs_add_le (actual i j-reference i j) (reference i j)
    rw [sub_add_cancel,abs_of_nonneg (nonnegative i j)] at ht
    linarith [error i j]
  have rows := Finset.sum_le_sum (s := Finset.univ.erase i) (fun j _ ↦ entry j)
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at rows
  have diag : reference i i-ε ≤ |actual i i| := by
    have h := (abs_le.mp (error i i)).1
    linarith [le_abs_self (actual i i)]
  have card : ((Finset.univ.erase i).card : ℝ)+1 = Fintype.card I := by
    exact_mod_cast Finset.card_erase_add_one (Finset.mem_univ i)
  simp only [Real.norm_eq_abs]
  have hc : ((Finset.univ.erase i).card : ℝ)*ε+ε = (Fintype.card I : ℝ)*ε := by
    rw [← card]
    ring
  linarith [gap i]

theorem approximate_code_rank {I C : Type*} [Fintype I] [Fintype C] [DecidableEq I]
    (reference actual : Matrix I I ℝ) (A : Matrix I C ℝ) (B : Matrix C I ℝ)
    (γ εP εcode : ℝ) (nonnegative : ∀ i j, 0 ≤ reference i j)
    (hP : 0 ≤ εP) (hcode : 0 ≤ εcode)
    (gap : ∀ i, γ ≤ reference i i-∑ j ∈ Finset.univ.erase i, reference i j)
    (nativeError : ∀ i j, |actual i j-reference i j| ≤ εP)
    (codeError : ∀ i j, |(A*B) i j-actual i j| ≤ εcode)
    (margin : (Fintype.card I : ℝ)*(εP+εcode) < γ) :
    (A*B).rank = Fintype.card I ∧ Fintype.card I ≤ Fintype.card C := by
  have error (i j : I) : |(A*B) i j-reference i j| ≤ εP+εcode := by
    have h := (abs_sub_le ((A*B) i j) (actual i j) (reference i j)).trans
      (add_le_add (codeError i j) (nativeError i j))
    linarith
  have rank := robust_response_rank reference (A*B) γ (εP+εcode) nonnegative
    (add_nonneg hP hcode) gap error margin
  exact ⟨rank,rank ▸ (Matrix.rank_mul_le_left A B).trans A.rank_le_card_width⟩

end
end MindFormal.CompanionSharedEvidence
