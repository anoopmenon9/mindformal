import MindFormal.Tools.FiniteDecisionTests
set_option linter.style.header false

namespace MindFormal.FocalMatching
noncomputable section
open scoped BigOperators

def transfer {A : Type*} [Fintype A] [DecidableEq A]
    (p d : A → ℝ) (ell : A) (a : A) : ℝ :=
  if a = ell then p a + ∑ b ∈ Finset.univ.erase ell, d b else p a - d a

theorem split_sum {A : Type*} [Fintype A] [DecidableEq A] (f : A → ℝ) (ell : A) :
    (∑ a, f a) = f ell + ∑ a ∈ Finset.univ.erase ell, f a := by
  exact (Finset.add_sum_erase Finset.univ f (Finset.mem_univ ell)).symm

theorem transfer_probability {A : Type*} [Fintype A] [DecidableEq A]
    (p d : A → ℝ) (ell : A) (hp : FiniteDecision.Probability p)
    (hd : ∀ a, a ≠ ell → d a ∈ Set.Icc 0 (p a)) :
    FiniteDecision.Probability (transfer p d ell) := by
  have hd0 : 0 ≤ ∑ a ∈ Finset.univ.erase ell, d a :=
    Finset.sum_nonneg fun a ha ↦ (hd a (Finset.ne_of_mem_erase ha)).1
  constructor
  · intro a
    unfold transfer
    split_ifs with h
    · exact add_nonneg (hp.1 a) hd0
    · exact sub_nonneg.mpr (hd a h).2
  · rw [split_sum _ ell]
    simp only [transfer, ite_true]
    have htail : (∑ a ∈ Finset.univ.erase ell,
        if a = ell then p a + ∑ b ∈ Finset.univ.erase ell, d b else p a - d a) =
        (∑ a ∈ Finset.univ.erase ell, p a) - ∑ a ∈ Finset.univ.erase ell, d a := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro a ha
      simp [Finset.ne_of_mem_erase ha]
    rw [htail]
    have hsum := split_sum p ell
    linarith [hp.2]

theorem matching_identity {A : Type*} [Fintype A] [DecidableEq A]
    (p d : A → ℝ) (ell : A) :
    (∑ a, transfer p d ell a ^ 2) - ∑ a, p a ^ 2 =
      2 * (∑ a ∈ Finset.univ.erase ell, d a * (p ell - p a)) +
        (∑ a ∈ Finset.univ.erase ell, d a) ^ 2 +
        ∑ a ∈ Finset.univ.erase ell, d a ^ 2 := by
  rw [split_sum (fun a ↦ transfer p d ell a ^ 2) ell,
    split_sum (fun a ↦ p a ^ 2) ell]
  have htail : (∑ a ∈ Finset.univ.erase ell, transfer p d ell a ^ 2) =
      (∑ a ∈ Finset.univ.erase ell, p a ^ 2) -
        2 * (∑ a ∈ Finset.univ.erase ell, d a * p a) +
        ∑ a ∈ Finset.univ.erase ell, d a ^ 2 := by
    calc
      _ = ∑ a ∈ Finset.univ.erase ell, (p a ^ 2 - 2 * (d a * p a) + d a ^ 2) := by
        apply Finset.sum_congr rfl
        intro a ha
        simp only [transfer, ite_eq_right (Finset.ne_of_mem_erase ha)]
        ring
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  have hcross : (∑ a ∈ Finset.univ.erase ell, d a * (p ell - p a)) =
      (∑ a ∈ Finset.univ.erase ell, d a) * p ell -
        ∑ a ∈ Finset.univ.erase ell, d a * p a := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [htail, hcross]
  simp only [transfer, ite_true]
  ring

theorem matching_increase {A : Type*} [Fintype A] [DecidableEq A]
    (p d : A → ℝ) (ell : A) (hp : FiniteDecision.Probability p)
    (hd : ∀ a, a ≠ ell → d a ∈ Set.Icc 0 (p a))
    (modal : ∀ a, p a ≤ p ell) (positive : ∃ a, a ≠ ell ∧ 0 < d a) :
    FiniteDecision.Probability (transfer p d ell) ∧
      (∑ a, p a ^ 2) < ∑ a, transfer p d ell a ^ 2 := by
  refine ⟨transfer_probability p d ell hp hd, ?_⟩
  have hc : 0 ≤ ∑ a ∈ Finset.univ.erase ell, d a * (p ell - p a) :=
    Finset.sum_nonneg fun a ha ↦ mul_nonneg
      (hd a (Finset.ne_of_mem_erase ha)).1 (sub_nonneg.mpr (modal a))
  obtain ⟨a, ha, had⟩ := positive
  have hs : 0 < ∑ a ∈ Finset.univ.erase ell, d a ^ 2 := by
    apply Finset.sum_pos'
    · intro b _
      exact sq_nonneg _
    · exact ⟨a, Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩, sq_pos_of_pos had⟩
  have he := matching_identity p d ell
  nlinarith [sq_nonneg (∑ a ∈ Finset.univ.erase ell, d a)]

/-- The declared independent anonymous picking instrument. This is the
expected diagonal indicator of the product of its two picking laws. -/
def anonymousMatch {A : Type*} [Fintype A] [DecidableEq A] (p : A → ℝ) : ℝ :=
  ∑ pair : A × A, (p pair.1 * p pair.2) * if pair.1 = pair.2 then 1 else 0

theorem anonymous_match_formula {A : Type*} [Fintype A] [DecidableEq A] (p : A → ℝ) :
    anonymousMatch p = ∑ a, p a ^ 2 := by
  simp [anonymousMatch, Fintype.sum_prod_type, mul_ite, pow_two]

theorem anonymous_matching_increases {A : Type*} [Fintype A] [DecidableEq A]
    (p d : A → ℝ) (ell : A) (hp : FiniteDecision.Probability p)
    (hd : ∀ a, a ≠ ell → d a ∈ Set.Icc 0 (p a))
    (modal : ∀ a, p a ≤ p ell) (positive : ∃ a, a ≠ ell ∧ 0 < d a) :
    FiniteDecision.Probability (transfer p d ell) ∧
      anonymousMatch p < anonymousMatch (transfer p d ell) ∧
      anonymousMatch (transfer p d ell) - anonymousMatch p =
        2 * (∑ a ∈ Finset.univ.erase ell, d a * (p ell - p a)) +
        (∑ a ∈ Finset.univ.erase ell, d a) ^ 2 +
        ∑ a ∈ Finset.univ.erase ell, d a ^ 2 := by
  simp only [anonymous_match_formula]
  exact ⟨(matching_increase p d ell hp hd modal positive).1,
    (matching_increase p d ell hp hd modal positive).2, matching_identity p d ell⟩

end
end MindFormal.FocalMatching
