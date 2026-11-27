import MindFormal.Run.A709HeldConcepts.PreparedRead
set_option linter.style.header false

namespace MindFormal.A709HeldConcepts
open MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal
variable {Ω A J Z : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- The declared physical input map is independent of actions. Native
value dependence and focus remain in the complete experiment. -/
structure TestPresentation
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (Z : Type*) where
  view : Z
  inputMap : ℝ≥0 → Z → GroupInput A N
  input_eq : ∀ t ω, E.observed.input t ω = inputMap t view
  information : MeasurableSpace Ω
  information_le : information ≤ ℱ 0

namespace TestPresentation

/-- The declared physical presentation evaluates to the actual prepared
input used by every learned row and the complete normalization pool. -/
theorem prepared_input
    {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
    {a : A} (Q : TestPresentation E Z) (P : PreparedRead E a) :
    P.input = Q.inputMap 0 Q.view a := by
  obtain ⟨ω, hω⟩ := P.initial.exists
  exact hω.2.1.symm.trans (congrFun (Q.input_eq 0 ω) a)

end TestPresentation

end MindFormal.A709HeldConcepts
