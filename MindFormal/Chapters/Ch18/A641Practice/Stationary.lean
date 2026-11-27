import MindFormal.Run.A641Practice.Stationary
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration A617Market
open scoped NNReal
variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- AS1/AS4's corrected stationary product identities, evaluated in time
occupation rather than the unweighted encounter law. The actual original
innovation expectation and sole activity-floor correction are retained. -/
@[clause "23.8" 36]
theorem result_23_8_36_L646
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (τ : Ω → ℝ≥0) (hphysical : PhysicalRange E)
    (h : ∀ a c, StationaryCoordinate E τ a c)
    (hx : ∀ a i, OccupationIntegrable (μ := μ) τ
      (fun t ω ↦ mindActivity (E.observed.path a t ω) i))
    (hr : ∀ a i l, OccupationIntegrable (μ := μ) τ
      (fun t ω ↦ mindTrace (E.observed.path a t ω) i l))
    (hT : ∀ a i, OccupationIntegrable (μ := μ) τ (activityTarget E a i)) :
    CompleteBalances E τ := complete_balances E τ hphysical h hx hr hT

/-- AS6 invokes the same full stationary products, not the exchangeable
teaching comparison's closed root. No moving moments are replaced. -/
@[clause "23.9" 25]
theorem result_23_9_25_L646
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (τ : Ω → ℝ≥0) (hphysical : PhysicalRange E)
    (h : ∀ a c, StationaryCoordinate E τ a c)
    (hx : ∀ a i, OccupationIntegrable (μ := μ) τ
      (fun t ω ↦ mindActivity (E.observed.path a t ω) i))
    (hr : ∀ a i l, OccupationIntegrable (μ := μ) τ
      (fun t ω ↦ mindTrace (E.observed.path a t ω) i l))
    (hT : ∀ a i, OccupationIntegrable (μ := μ) τ (activityTarget E a i)) :
    CompleteBalances E τ := complete_balances E τ hphysical h hx hr hT

end
end MindFormal.A641Practice
