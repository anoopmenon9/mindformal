import MindFormal.Example.A897RecallCompletion.TwelveDisplay

set_option linter.style.header false
set_option linter.style.longLine false

/-! Bind the displayed protocol to ONE complete experiment's causal
receipts. The free prompt contains no serial-position or word probe. -/
namespace MindFormal.A897RecallCompletion
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- The word component has no assigned-value argument. Support
separation and the lexical/numeral interpretation of these input vectors
belong to the acquired-preparation adapter. Receipts after the test,
including feedback, are unrestricted. -/
def LiteralDisplayProtocol (wordDrive numeralDrive : Fin 12 → GroupInput A N)
    (prompt : GroupInput A N) (assigned : Ω → Equiv.Perm (Fin 12)) : Prop :=
  ∀ t : ℝ≥0, t < 32 → ∀ history ω,
    E.receipts.emit t history ω = twelveDisplayInput wordDrive numeralDrive prompt (assigned ω) t

theorem native_literal_input (wordDrive numeralDrive : Fin 12 → GroupInput A N)
    (prompt : GroupInput A N) (assigned : Ω → Equiv.Perm (Fin 12))
    (C : LiteralDisplayProtocol E wordDrive numeralDrive prompt assigned) :
    (∀ t : ℝ≥0, t < 32 → ∀ ω, E.observed.input t ω =
      twelveDisplayInput wordDrive numeralDrive prompt (assigned ω) t) ∧
    (∀ t : ℝ≥0, t ∈ Ico (12 : ℝ≥0) 32 → ∀ ω, E.observed.input t ω = prompt) := by
  have hinput (t : ℝ≥0) (ht : t < 32) (ω : Ω) : E.observed.input t ω =
      twelveDisplayInput wordDrive numeralDrive prompt (assigned ω) t := by
    rw [E.receipts.actual t ω, C t ht]
  exact ⟨hinput, fun t ht ω ↦ (hinput t ht.2 ω).trans
    (twelveDisplayInput_prompt wordDrive numeralDrive prompt (assigned ω) t ht)⟩

end
end MindFormal.A897RecallCompletion
