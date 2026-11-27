import MindFormal.Tools.CompanionTransactions.FiniteHarmonic
import Mathlib.MeasureTheory.Measure.Continuity

set_option linter.style.header false

namespace MindFormal.CompanionTransactions
noncomputable section
open Set MeasureTheory
open scoped ENNReal
attribute [local instance] Classical.propDecidable Classical.decEq

namespace FiniteMarkovCertificate
variable {Ω Q : Type*} [mΩ : MeasurableSpace Ω] [Fintype Q]
  {μ : Measure Ω} {past : Filtration ℕ mΩ}
  {process : ℕ → Ω → Q} {P : Q → Q → ℝ≥0∞}
  (C : FiniteMarkovCertificate μ past process P)
include C

theorem initial_total [IsProbabilityMeasure μ] : (∑ x, μ {ω | process 0 ω = x}) = 1 := by
  have h := sum_measure_preimage_singleton (μ := μ) Finset.univ (f := process 0)
    (fun y _ ↦ (past.le 0) _ (C.atoms 0 y))
  simp only [Set.preimage, Set.mem_singleton_iff] at h
  simpa using h

theorem accepting_mass (A : Set Q) (n : ℕ) :
    μ {ω | process n ω ∈ A} =
      ∑ x, μ {ω | process 0 ω = x} * hitMass P A n x := by
  let F : Finset Q := Finset.univ.filter (· ∈ A)
  have hf : (F : Set Q) = A := by ext y; simp [F]
  have h := sum_measure_preimage_singleton (μ := μ) F (f := process n)
    (fun y _ ↦ (past.le n) _ (C.atoms n y))
  rw [hf] at h
  simp only [Set.preimage, Set.mem_singleton_iff] at h
  rw [← h]
  simp_rw [C.marginal n]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [hitMass_eq_matrix, Finset.mul_sum]

set_option maxHeartbeats 800000 in
-- Elaborating the finite sums of suprema requires the larger local budget.
/-- The accepting events are increasing because actual terminal marks
are absorbing. The complete probability is derived by continuity from below. -/
theorem eventual_mass (A : Set Q) (closed : SupportClosed P A)
    (absorbs : ∀ n ω, process n ω ∈ A → process (n + 1) ω ∈ A) :
    μ {ω | ∃ n, process n ω ∈ A} =
      ∑ x, μ {ω | process 0 ω = x} * hitLimit P A x := by
  have hm : Monotone (fun n ↦ {ω | process n ω ∈ A}) :=
    monotone_nat_of_le_succ (fun n ω hω ↦ absorbs n ω hω)
  calc
    _ = ⨆ n, μ {ω | process n ω ∈ A} := by
      rw [show {ω | ∃ n, process n ω ∈ A} = ⋃ n, {ω | process n ω ∈ A} by
        ext ω; simp]
      exact hm.measure_iUnion
    _ = ⨆ n, ∑ x, μ {ω | process 0 ω = x} * hitMass P A n x := by
      simp only [C.accepting_mass]
    _ = ∑ x, ⨆ n, μ {ω | process 0 ω = x} * hitMass P A n x :=
      (ENNReal.finsetSum_iSup_of_monotone (s := Finset.univ)
        (f := fun x n ↦ μ {ω | process 0 ω = x} * hitMass P A n x)
        (fun x ↦ fun n m h ↦
        mul_le_mul le_rfl (hitMass_mono P C.stochastic A closed x h) zero_le zero_le)).symm
    _ = _ := by simp only [hitLimit, ENNReal.mul_iSup]

theorem eventual_one [IsProbabilityMeasure μ] (A : Set Q) (closed : SupportClosed P A)
    (absorbs : ∀ n ω, process n ω ∈ A → process (n + 1) ω ∈ A) :
    μ {ω | ∃ n, process n ω ∈ A} = 1 ↔
      ∀ x, 0 < μ {ω | process 0 ω = x} → hitLimit P A x = 1 := by
  rw [C.eventual_mass A closed absorbs]
  constructor
  · intro h x hx
    have hsum : (∑ x, μ {ω | process 0 ω = x} * hitLimit P A x) =
        ∑ x, μ {ω | process 0 ω = x} := h.trans C.initial_total.symm
    have ht := finite_sum_terms_eq (fun y ↦ by
      simpa only [mul_one] using mul_le_mul
        (le_refl (μ {ω | process 0 ω = y})) (hitLimit_le_one P C.stochastic A y)
        zero_le zero_le) (fun y ↦ measure_ne_top μ _) hsum x
    exact (ENNReal.mul_right_inj (ne_of_gt hx) (measure_ne_top μ _)).mp
      (by simpa only [mul_one] using ht)
  · intro h
    calc
      _ = ∑ x, μ {ω | process 0 ω = x} := by
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : μ {ω | process 0 ω = x} = 0
        · simp [hx]
        · rw [h x (pos_iff_ne_zero.mpr hx), mul_one]
      _ = 1 := C.initial_total

/-- The closed-class criterion for the actual marked probability. This
uses full-past homogeneity and actual absorbing marks, never independent
blocks or a supplied eventual-success event. -/
theorem almostSure_classes [IsProbabilityMeasure μ] (A : Set Q) (closed : SupportClosed P A)
    (absorbs : ∀ n ω, process n ω ∈ A → process (n + 1) ω ∈ A) :
    μ {ω | ∃ n, process n ω ∈ A} = 1 ↔
      ∀ D : Finset Q, ClosedRecurrentClass P D →
        (∃ x y n, 0 < μ {ω | process 0 ω = x} ∧ y ∈ D ∧ supportPath P n x y) →
          (D : Set Q) ⊆ A := by
  rw [C.eventual_one A closed absorbs]
  constructor
  · intro h D hd hreach
    obtain ⟨x, y, n, hx, hy, hn⟩ := hreach
    exact (hitLimit_one_iff_classes P C.stochastic A closed x).mp (h x hx)
      D hd ⟨y, hy, n, hn⟩
  · intro h x hx
    apply (hitLimit_one_iff_classes P C.stochastic A closed x).mpr
    intro D hd hreach
    obtain ⟨y, hy, n, hn⟩ := hreach
    exact h D hd ⟨x, y, n, hx, hy, hn⟩

end FiniteMarkovCertificate
end
end MindFormal.CompanionTransactions
