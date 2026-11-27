import MindFormal.Run.CompanionTransactions.MarkovQuotient
import MindFormal.Tools.CompanionTransactions.MarkovAlmostSure
import MindFormal.Tools.CompanionTransactions.ClassDecision

set_option linter.style.header false

namespace MindFormal.CompanionTransactions
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal ENNReal

variable {Ω A J Q : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
  [Fintype Q] [DecidableEq Q]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- Probability one for the actual first marked native act is decided by
the finite closed support classes. Absorption is required of both the
quotient matrix and its actual marked paths. Physical motion and both
native clocks continue after the absorbing record flag has been set. -/
theorem native_markov_almostSure
    (E : NativeExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (a : A) (w : Fin (N a)) (process : ℕ → Ω → Q) (P : Q → Q → ℝ≥0∞)
    [DecidableRel (fun x y => 0 < P x y)]
    (C : FiniteMarkovCertificate μ (integerPast ℱ) process P)
    (S accept : Finset Q)
    (support : ∀ x, x ∈ S ↔ 0 < μ {ω | process 0 ω = x})
    (retains : ∀ k ω, process k ω ∈ accept ↔
      ω ∈ firstAccepts E.observed k a w)
    (closed : SupportClosed P (accept : Set Q))
    (absorbs : ∀ k ω, process k ω ∈ accept → process (k + 1) ω ∈ accept) :
    (μ {ω | ∃ k : ℕ, ω ∈ firstAccepts E.observed k a w} = 1 ↔
      ∀ D : Finset Q, ClosedRecurrentClass P D →
        (∃ x ∈ S, ∃ y ∈ D, ∃ k, supportPath P k x y) → D ⊆ accept) ∧
    (classDecision P S accept = true ↔
      μ {ω | ∃ k : ℕ, ω ∈ firstAccepts E.observed k a w} = 1) := by
  have he : {ω | ∃ k, process k ω ∈ accept} =
      {ω | ∃ k : ℕ, ω ∈ firstAccepts E.observed k a w} := by
    ext ω
    simp only [Set.mem_ofPred_eq, retains]
  have hc := C.almostSure_classes (accept : Set Q) closed absorbs
  simp only [Finset.mem_coe] at hc
  rw [he] at hc
  have hm : (∀ D : Finset Q, ClosedRecurrentClass P D →
      (∃ x y k, 0 < μ {ω | process 0 ω = x} ∧ y ∈ D ∧ supportPath P k x y) →
        D ⊆ accept) ↔
      ∀ D : Finset Q, ClosedRecurrentClass P D →
        (∃ x ∈ S, ∃ y ∈ D, ∃ k, supportPath P k x y) → D ⊆ accept := by
    simp only [support]
    aesop
  have h := hc.trans hm
  exact ⟨h, (classDecision_correct P S accept).trans h.symm⟩

end
end MindFormal.CompanionTransactions
