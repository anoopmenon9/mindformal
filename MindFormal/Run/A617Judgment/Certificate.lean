import MindFormal.Run.A595Finite.Event
set_option linter.style.header false

namespace MindFormal.A617Judgment
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open CountableContinuationRepair CountableScopeRepair A595Finite
open scoped NNReal ENNReal Topology BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {H : ℝ≥0}

/-- The event is constructed from primitive stopped brackets; the enclosure
is on the given experiment and its original innovations. -/
theorem certificate_event (P : Parameters E a H) (Q : Noise P) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ P.stream ∧
      1 - Q.failure ≤ μ.real good ∧ ∀ ω ∈ good,
        (H : WithTop ℝ≥0) < P.stop ω ∧
        (∀ t ≤ H, InCorridorBox 0 P.X P.Xr P.W P.v (E.observed.path a t ω)) ∧
        ∀ c (t : ℝ≥0), t ≤ H →
          |CompleteProjection.coordinateInnovation E a c t ω| ≤ P.allowance c := by
  obtain ⟨good, hm, hs, hp, he⟩ := Q.event
  refine ⟨good, hm, hs, hp, fun ω hω ↦ ?_⟩
  obtain ⟨R, ht, hb, hn⟩ := he ω hω
  refine ⟨ht, hb, fun c t htime ↦ ?_⟩
  simpa only [R.innovation] using hn c t htime

end
end MindFormal.A617Judgment
