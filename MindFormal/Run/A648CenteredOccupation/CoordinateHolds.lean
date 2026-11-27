import MindFormal.Run.A648CenteredOccupation.FirstMoments

set_option linter.style.header false

namespace MindFormal.A648CenteredOccupation
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld ItoFiltration A617Market
open CountableScopeRepair.CompleteProjection
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- The physical native boundary family. Localization adds no boundary here. -/
structure NativeBoundaries : Prop where
  activity_lower : ∀ a i, (E.normal.range a).lower (.inr (.inl i)) = some 0
  activity_upper : ∀ a i, (E.normal.range a).upper (.inr (.inl i)) = none
  relation_lower : ∀ a i j, (E.normal.range a).lower (.inl (i, j)) = none
  relation_upper : ∀ a i j, (E.normal.range a).upper (.inl (i, j)) = none
  value_lower : ∀ a i k v,
    (E.normal.range a).lower (.inr (.inr (.inl (i, k, v)))) = none
  value_upper : ∀ a i k v,
    (E.normal.range a).upper (.inr (.inr (.inl (i, k, v)))) = none

/-- First-moment passage holds for precisely the noisy native coordinates.
D4 requires no extra passage hypothesis: admission proves its innovation zero. -/
structure FirstMomentPassages (τ : Ω → ℝ≥0) where
  activity : ∀ a i, FirstMomentUnstopping E τ a (.inr (.inl i))
  relation : ∀ a i j, FirstMomentUnstopping E τ a (.inl (i, j))
  value : ∀ a i k v, FirstMomentUnstopping E τ a (.inr (.inr (.inl (i, k, v))))

/-- Coordinatewise centering on the actual continuation, deriving the D4 case
from native zero loading and every other case from the stopped-expectation hold. -/
theorem all_centered_balances [Countable J] (τ : Ω → ℝ≥0)
    (stationary : ∀ a c, StationaryCoordinate E τ a c)
    (passage : FirstMomentPassages E τ) :
    ∀ a c, occupation (μ := μ) τ (fun t ω ↦ writer E a t ω c) +
      pushRate E τ a c = 0 := by
  intro a c
  rcases c with ⟨i, j⟩ | i | ⟨i, k, v⟩ | ⟨i, l⟩
  · exact centered_balance E τ a _ (stationary a _) (passage.relation a i j)
  · exact centered_balance E τ a _ (stationary a _) (passage.activity a i)
  · exact centered_balance E τ a _ (stationary a _) (passage.value a i k v)
  · have hz : (∫ ω, coordinateInnovation E a (.inr (.inr (.inr (i, l))))
        (τ ω) ω ∂μ) = 0 := by
      rw [integral_congr_ae ((trace_innovation_zero E a i l).mono
        fun ω hω ↦ hω (τ ω))]
      exact integral_zero _ _
    exact occupation_balance_centered E τ a _ (stationary a _).initial
      (stationary a _).drift (stationary a _).push (stationary a _).innovation
      hz (stationary a _).law

end
end MindFormal.A648CenteredOccupation
