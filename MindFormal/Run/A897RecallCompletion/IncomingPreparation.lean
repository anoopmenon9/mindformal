import MindFormal.Run.A897RecallCompletion.AcquiredInputs
import MindFormal.Tools.A897RecallCompletion.SignedRow

set_option linter.style.header false
set_option linter.style.longLine false

/-! Price the changing full signed II row by its individual coefficients
and actual activities. This supplies the remainder envelope used after III
credit; neither a target error nor a V-event condition is a premise. -/
namespace MindFormal.A897RecallCompletion
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

structure IncomingPreparation (a : A) (i : Fin (N a)) (ω : Ω) (t : ℝ≥0)
    (reference error : ℝ) where
  residue : ℝ
  relation : Fin (N a) → ℝ
  activity : Fin (N a) → ℝ
  residueError : ℝ
  relationError : Fin (N a) → ℝ
  activityError : Fin (N a) → ℝ
  activityUpper : Fin (N a) → ℝ
  residue_bound : |(E.observed.member a).drift.residue
    (mindTrace (E.observed.path a t ω) i) - residue| ≤ residueError
  relations : ∀ l, |mindRelation (E.observed.path a t ω) i l - relation l| ≤ relationError l
  activities : ∀ l, |mindActivity (E.observed.path a t ω) l - activity l| ≤ activityError l
  magnitudes : ∀ l, |mindActivity (E.observed.path a t ω) l| ≤ activityUpper l
  comparison : residue + ∑ l, relation l * activity l = reference
  price : residueError + ∑ l, (relationError l * activityUpper l + |relation l| * activityError l) ≤ error

theorem native_prepared_incoming (a : A) (i : Fin (N a)) (ω : Ω) (t : ℝ≥0)
    (reference error : ℝ) (C : IncomingPreparation E a i ω t reference error) :
    |listRemainder E a i ω t - reference| ≤ error := by
  have h := signed_row_error (mindRelation (E.observed.path a t ω) i)
    (mindActivity (E.observed.path a t ω)) C.relation C.activity C.relationError C.activityError
    C.activityUpper C.residue_bound C.relations C.activities C.magnitudes
  rw [C.comparison] at h
  exact h.trans C.price

end
end MindFormal.A897RecallCompletion
