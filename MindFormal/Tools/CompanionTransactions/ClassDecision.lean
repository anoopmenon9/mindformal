import MindFormal.Tools.CompanionTransactions.FiniteClasses

set_option linter.style.header false

namespace MindFormal.CompanionTransactions
open Set
open scoped ENNReal

variable {Q : Type*} [Fintype Q] [DecidableEq Q]
  (P : Q → Q → ℝ≥0∞) [DecidableRel (fun x y => 0 < P x y)]

/-- Closure is decidable by inspecting all finitely many supported edges. -/
instance supportClosedDecidable (D : Finset Q) : Decidable (SupportClosed P (D : Set Q)) :=
  inferInstanceAs (Decidable (∀ x, x ∈ D → ∀ y, 0 < P x y → y ∈ D))

/-- Minimal nonempty closed sets can be tested by finite enumeration of subsets. -/
instance recurrentClassDecidable (D : Finset Q) : Decidable (ClosedRecurrentClass P D) :=
  inferInstanceAs (Decidable (D.Nonempty ∧ SupportClosed P (D : Set Q) ∧
    ∀ E : Finset Q, E.Nonempty → SupportClosed P (E : Set Q) → E ⊆ D → D ⊆ E))

/-- Effective closed-class test, using only equality, finite initial/accepting
sets and the supplied decidable positive-support relation. No real-weight
comparison or eventual-acceptance oracle occurs in this procedure. -/
def classDecision (S A : Finset Q) : Bool :=
  decide (∀ D : Finset Q, ClosedRecurrentClass P D →
    (∃ y ∈ D, graphDecision (fun x y => 0 < P x y) S {y} = true) → D ⊆ A)

theorem classDecision_correct (S A : Finset Q) :
    classDecision P S A = true ↔
      ∀ D : Finset Q, ClosedRecurrentClass P D →
        (∃ x ∈ S, ∃ y ∈ D, ∃ n, supportPath P n x y) → D ⊆ A := by
  simp only [classDecision, decide_eq_true_eq]
  constructor
  · intro h D hd hr
    obtain ⟨x, hx, y, hy, n, hn⟩ := hr
    apply h D hd
    refine ⟨y, hy, (graphDecision_correct P S {y}).mpr ?_⟩
    exact ⟨x, hx, y, Finset.mem_singleton_self y, n, hn⟩
  · intro h D hd hr
    obtain ⟨y, hy, hn⟩ := hr
    obtain ⟨x, hx, z, hz, n, hp⟩ := (graphDecision_correct P S {y}).mp hn
    have he : z = y := Finset.mem_singleton.mp hz
    exact h D hd ⟨x, hx, y, hy, n, he ▸ hp⟩

end MindFormal.CompanionTransactions
