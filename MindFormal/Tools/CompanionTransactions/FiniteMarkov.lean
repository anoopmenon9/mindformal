import MindFormal.Tools.CompanionTransactions.AbsorbingGraph
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

set_option linter.style.header false

namespace MindFormal.CompanionTransactions
noncomputable section
open Set
open scoped ENNReal
attribute [local instance] Classical.propDecidable

/-- Cylinder weights of a finite homogeneous transition matrix. For an
absorbing accepting set, the accepting occupation at step n is precisely
acceptance by n. Initial weights specify the original initial support. -/
def markovMass {Q : Type*} [Fintype Q] (P : Q → Q → ℝ≥0∞) : ℕ → Q → Q → ℝ≥0∞
  | 0, x, y => if x = y then 1 else 0
  | n + 1, x, y => ∑ z, P x z * markovMass P n z y

/-- Support paths refer only to edges, not to numerical path weights. -/
def supportPath {Q : Type*} (P : Q → Q → ℝ≥0∞) : ℕ → Q → Q → Prop
  | 0, x, y => x = y
  | n + 1, x, y => ∃ z, 0 < P x z ∧ supportPath P n z y

theorem markovMass_positive {Q : Type*} [Fintype Q]
    (P : Q → Q → ℝ≥0∞) (n : ℕ) (x y : Q) :
    0 < markovMass P n x y ↔ supportPath P n x y := by
  induction n generalizing x y with
  | zero => by_cases h : x = y <;> simp [markovMass, supportPath, h]
  | succ n ih =>
    simp only [markovMass, supportPath, Finset.sum_pos_iff, Finset.mem_univ,
      true_and, ENNReal.mul_pos_iff, ih]

def eventualAcceptance {Q : Type*} [Fintype Q] (P : Q → Q → ℝ≥0∞)
    (initial : Q → ℝ≥0∞) (accept : Set Q) : ℝ≥0∞ :=
  ⨆ n : ℕ, ∑ x, initial x * ∑ y ∈ Finset.univ.filter (· ∈ accept), markovMass P n x y

theorem eventualAcceptance_positive {Q : Type*} [Fintype Q]
    (P : Q → Q → ℝ≥0∞) (initial : Q → ℝ≥0∞) (accept : Set Q) :
    0 < eventualAcceptance P initial accept ↔
      ∃ x y n, 0 < initial x ∧ y ∈ accept ∧ supportPath P n x y := by
  have hp (n : ℕ) :
      (0 < ∑ x, initial x * ∑ y ∈ Finset.univ.filter (· ∈ accept), markovMass P n x y) ↔
      ∃ x y, 0 < initial x ∧ y ∈ accept ∧ supportPath P n x y := by
    simp only [Finset.sum_pos_iff, Finset.mem_univ, true_and, ENNReal.mul_pos_iff,
      Finset.mem_filter, markovMass_positive]
    aesop
  constructor
  · intro h
    by_contra hn
    have hz (n : ℕ) :
        (∑ x, initial x * ∑ y ∈ Finset.univ.filter (· ∈ accept), markovMass P n x y) = 0 := by
      apply le_antisymm _ zero_le
      apply le_of_not_gt
      intro hh
      obtain ⟨x, y, hx, hy, hpath⟩ := (hp n).mp hh
      exact hn ⟨x, y, n, hx, hy, hpath⟩
    simp only [eventualAcceptance, hz, iSup_const] at h
    exact lt_irrefl 0 h
  · rintro ⟨x, y, n, hx, hy, hpath⟩
    apply ((hp n).mpr ⟨x, y, hx, hy, hpath⟩).trans_le
    exact le_iSup (fun n : ℕ =>
      ∑ x, initial x * ∑ y ∈ Finset.univ.filter (· ∈ accept), markovMass P n x y) n

end
end MindFormal.CompanionTransactions
