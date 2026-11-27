import MindFormal.Tools.CompanionTransactions.FiniteReach
import Mathlib.Probability.Process.Filtration

set_option linter.style.header false

namespace MindFormal.CompanionTransactions
noncomputable section
open Set MeasureTheory
open scoped ENNReal

theorem markovMass_succ_right {Q : Type*} [Fintype Q]
    (P : Q → Q → ℝ≥0∞) (n : ℕ) (x y : Q) :
    markovMass P (n+1) x y = ∑ z, markovMass P n x z * P z y := by
  classical
  induction n generalizing x y with
  | zero => simp [markovMass]
  | succ n ih =>
    change (∑ z, P x z * markovMass P (n+1) z y) =
      ∑ w, (∑ z, P x z * markovMass P n z w) * P w y
    simp_rw [ih, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]

/-- A finite homogeneous quotient is certified against the COMPLETE past
sigma algebra, not just its current label. The conditional transition rule
is given on every past event; initial support is read from the actual run.
This does not assume any reachability or eventual-acceptance conclusion. -/
structure FiniteMarkovCertificate {Ω Q : Type*} [mΩ : MeasurableSpace Ω] [Fintype Q]
    (μ : Measure Ω) (past : Filtration ℕ mΩ) (process : ℕ → Ω → Q)
    (P : Q → Q → ℝ≥0∞) where
  atoms : ∀ n y, MeasurableSet[past n] {ω | process n ω = y}
  stochastic : ∀ x, ∑ y, P x y = 1
  transition : ∀ n (D : Set Ω), MeasurableSet[past n] D → ∀ y,
    μ (D ∩ {ω | process (n+1) ω = y}) =
      ∑ x, μ (D ∩ {ω | process n ω = x}) * P x y

namespace FiniteMarkovCertificate
variable {Ω Q : Type*} [mΩ : MeasurableSpace Ω] [Fintype Q]
  {μ : Measure Ω} {past : Filtration ℕ mΩ} {process : ℕ → Ω → Q}
  {P : Q → Q → ℝ≥0∞} (C : FiniteMarkovCertificate μ past process P)
include C

theorem marginal (n : ℕ) (y : Q) :
    μ {ω | process n ω = y} =
      ∑ x, μ {ω | process 0 ω = x} * markovMass P n x y := by
  classical
  induction n generalizing y with
  | zero => simp [markovMass]
  | succ n ih =>
    have h := C.transition n univ MeasurableSet.univ y
    simp only [univ_inter] at h
    rw [h]
    simp_rw [ih, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [markovMass_succ_right, Finset.mul_sum]
    simp only [mul_assoc]

theorem atom_positive (n : ℕ) (y : Q) :
    0 < μ {ω | process n ω = y} ↔
      ∃ x, 0 < μ {ω | process 0 ω = x} ∧ supportPath P n x y := by
  rw [C.marginal]
  simp only [Finset.sum_pos_iff, Finset.mem_univ, true_and, ENNReal.mul_pos_iff,
    markovMass_positive]

/-- Acceptance at some finite stage is a countable union of actual
marked events. Its positivity is equivalent to a positive support path. -/
theorem positive_eventual (accept : Set Q) :
    0 < μ {ω | ∃ n, process n ω ∈ accept} ↔
      ∃ x y n, 0 < μ {ω | process 0 ω = x} ∧ y ∈ accept ∧ supportPath P n x y := by
  classical
  have hz : μ {ω | ∃ n, process n ω ∈ accept} = 0 ↔
      ∀ n y, y ∈ accept → μ {ω | process n ω = y} = 0 := by
    rw [show {ω | ∃ n, process n ω ∈ accept} =
      ⋃ n, ⋃ y ∈ accept, {ω | process n ω = y} by ext ω; simp]
    simp only [measure_iUnion_null_iff]
  constructor
  · intro hp
    by_contra hn
    have hzero : μ {ω | ∃ n, process n ω ∈ accept} = 0 := hz.mpr (by
      intro n y hy
      apply le_antisymm _ zero_le
      apply le_of_not_gt
      intro hpos
      obtain ⟨x, hx, hpath⟩ := (C.atom_positive n y).mp hpos
      exact hn ⟨x, y, n, hx, hy, hpath⟩)
    exact (ne_of_gt hp) hzero
  · rintro ⟨x, y, n, hx, hy, hpath⟩
    exact ((C.atom_positive n y).mpr ⟨x, hx, hpath⟩).trans_le
      (measure_mono (fun ω he ↦ ⟨n, (show process n ω = y from he) ▸ hy⟩))

/-- The finite Boolean support procedure decides actual marked acceptance.
Both the given initial support and edge support are effective inputs. -/
theorem decides_positive [DecidableEq Q] [DecidableRel (fun x y => 0 < P x y)]
    (S A : Finset Q) (hs : ∀ x, x ∈ S ↔ 0 < μ {ω | process 0 ω = x}) :
    graphDecision (fun x y => 0 < P x y) S A = true ↔
      0 < μ {ω | ∃ n, process n ω ∈ A} := by
  rw [graphDecision_correct]
  have hp := C.positive_eventual (A : Set Q)
  simp only [Finset.mem_coe] at hp
  rw [hp]
  simp only [hs]
  aesop

end FiniteMarkovCertificate
end
end MindFormal.CompanionTransactions
