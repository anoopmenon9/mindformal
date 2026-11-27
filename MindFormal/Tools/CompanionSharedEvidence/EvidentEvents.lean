import MindFormal.Tools.A630NativeMargins.Information
import Mathlib.Probability.ProbabilityMassFunction.Constructions

set_option linter.style.header false

namespace MindFormal.CompanionSharedEvidence
noncomputable section
open Set MeasureTheory

variable {X I : Type*}

/-- The actual common-prior posterior on a declared private information cell. -/
def posterior [MeasurableSpace X] (π : Measure X) (P : Setoid X) (E : Set X) (x : X) : ℝ :=
  (π (E ∩ {y | P x y})).toReal / (π {y | P x y}).toReal

theorem posterior_mono [MeasurableSpace X] (π : Measure X) [IsFiniteMeasure π]
    (P : Setoid X) {E F : Set X} (h : E ⊆ F) (x : X) :
    posterior π P E x ≤ posterior π P F x := by
  apply div_le_div_of_nonneg_right _ ENNReal.toReal_nonneg
  exact ENNReal.toReal_mono (measure_ne_top π _) (measure_mono (inter_subset_inter_left _ h))

/-- This operator does not impose truth of E. Calibration means the native
belief read agrees with this posterior; it is a separate supplied premise. -/
def everyoneBelieves [MeasurableSpace X] (π : Measure X) (P : I → Setoid X)
    (p : ℝ) (E : Set X) : Set X := {x | ∀ i, p ≤ posterior π (P i) E x}

theorem everyoneBelieves_mono [MeasurableSpace X] (π : Measure X) [IsFiniteMeasure π]
    (P : I → Setoid X) (p : ℝ) : Monotone (everyoneBelieves π P p) := by
  intro E F h x hx i
  exact (hx i).trans (posterior_mono π (P i) h x)

def evidenceIter (B : Set X → Set X) (E : Set X) : ℕ → Set X
  | 0 => B E
  | n+1 => B E ∩ B (evidenceIter B E n)

def commonBelief (B : Set X → Set X) (E : Set X) : Set X :=
  {x | ∃ F : Set X, x ∈ F ∧ F ⊆ B F ∧ F ⊆ B E}

theorem evidenceIter_antitone (B : Set X → Set X) (mono : Monotone B) (E : Set X) :
    Antitone (evidenceIter B E) := by
  apply antitone_nat_of_succ_le
  intro n
  induction n with
  | zero => exact inter_subset_left
  | succ n ih => exact inter_subset_inter (Subset.refl _) (mono ih)

theorem evident_subset_iter (B : Set X → Set X) (mono : Monotone B)
    (E F : Set X) (evident : F ⊆ B F) (supports : F ⊆ B E) :
    ∀ n, F ⊆ evidenceIter B E n := by
  intro n
  induction n with
  | zero => exact supports
  | succ n ih => exact subset_inter supports (evident.trans (mono ih))

/-- The finite OM3.1 algorithm stabilizes and its output is exactly the greatest
p-evident support of everyone's belief of E, whether E is true or false. -/
theorem finite_evident_test [Finite X] (B : Set X → Set X) (mono : Monotone B) (E : Set X) :
    ∃ n ≤ (B E).ncard,
      commonBelief B E = evidenceIter B E n ∧
      evidenceIter B E n ⊆ B (evidenceIter B E n) ∧
      evidenceIter B E n ⊆ B E ∧
      ∀ m, n ≤ m → evidenceIter B E m = evidenceIter B E n := by
  have ha := evidenceIter_antitone B mono E
  have hcard : Antitone (fun n ↦ (evidenceIter B E n).ncard) :=
    fun n m hnm ↦ ncard_mono (ha hnm)
  have hnext : ∀ m, (evidenceIter B E m).ncard = (evidenceIter B E (m+1)).ncard →
      (evidenceIter B E (m+1)).ncard = (evidenceIter B E (m+2)).ncard := by
    intro m hm
    have he : evidenceIter B E (m+1) = evidenceIter B E m :=
      eq_of_subset_of_ncard_le (ha (Nat.le_succ m)) (by omega)
    have hh : evidenceIter B E (m+2) = evidenceIter B E (m+1) :=
      congrArg (fun F ↦ B E ∩ B F) he
    rw [hh]
  obtain ⟨n, hn, hs⟩ := Nat.stabilises_of_antitone hcard hnext
  have stable (m : ℕ) (hm : n ≤ m) : evidenceIter B E m = evidenceIter B E n :=
    eq_of_subset_of_ncard_le (ha hm) (by rw [hs m hm])
  have fixed := stable (n+1) (Nat.le_succ n)
  have evident : evidenceIter B E n ⊆ B (evidenceIter B E n) := by
    intro x hx
    rw [← fixed] at hx
    exact hx.2
  have supports : evidenceIter B E n ⊆ B E := ha (Nat.zero_le n)
  refine ⟨n, hn, ?_, evident, supports, stable⟩
  apply Subset.antisymm
  · rintro x ⟨F, hx, he, hs⟩
    exact evident_subset_iter B mono E F he hs n hx
  · intro x hx
    exact ⟨_, hx, evident, supports⟩

end
end MindFormal.CompanionSharedEvidence
