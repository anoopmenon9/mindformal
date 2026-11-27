import MindFormal.Run.A666Repairs.Centered
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A666Repairs
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration A617Market A641Practice
open scoped NNReal
variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- P: AS1/AS4's centered complete stationary balances.
H: A supplied complete stationary augmented regime
in its physical range, positive finite H, all stated
native moments and equal endpoint laws, and every
actual original innovation's zero integral at H.
C: The gain-weighted full II products and every III
kind and horizon mean vanish. D4 equates activity
and trace means. Activity keeps its nonnegative
physical zero-floor regulator rate in the balance.
The supplied regime's existence is not a conclusion. -/
@[clause "23.8" 36]
theorem result_23_8_36_L667
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (H : ℝ≥0) (hH : 0 < H) (hphysical : PhysicalRange E)
    (h : ∀ a c, StationaryCoordinate E (fun _ ↦ H) a c)
    (hz : ∀ a c, (∫ ω, CountableScopeRepair.CompleteProjection.coordinateInnovation E a c H ω ∂μ)=0)
    (hx : ∀ a i, OccupationIntegrable (μ := μ) (fun _ ↦ H)
      (fun t ω ↦ mindActivity (E.observed.path a t ω) i))
    (hr : ∀ a i l, OccupationIntegrable (μ := μ) (fun _ ↦ H)
      (fun t ω ↦ mindTrace (E.observed.path a t ω) i l))
    (hT : ∀ a i, OccupationIntegrable (μ := μ) (fun _ ↦ H) (activityTarget E a i)) :
    CenteredBalances E H := centered_balances E H hH hphysical h hz hx hr hT

/-- P: AS6's centered general stationary balances.
H: The same complete supplied AS1 augmented regime,
physical range, positive H, native coordinate and
occupation moments, and actual original innovation
integrals zero at this horizon.
C: Both full II writers and every III kind and
horizon are centered, retaining moving gain and all
joint products. D4 means agree and activity keeps
the nonnegative physical lower-regulator rate.
The conclusion concerns the supplied regime. -/
@[clause "23.9" 25]
theorem result_23_9_25_L667
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (H : ℝ≥0) (hH : 0 < H) (hphysical : PhysicalRange E)
    (h : ∀ a c, StationaryCoordinate E (fun _ ↦ H) a c)
    (hz : ∀ a c, (∫ ω, CountableScopeRepair.CompleteProjection.coordinateInnovation E a c H ω ∂μ)=0)
    (hx : ∀ a i, OccupationIntegrable (μ := μ) (fun _ ↦ H)
      (fun t ω ↦ mindActivity (E.observed.path a t ω) i))
    (hr : ∀ a i l, OccupationIntegrable (μ := μ) (fun _ ↦ H)
      (fun t ω ↦ mindTrace (E.observed.path a t ω) i l))
    (hT : ∀ a i, OccupationIntegrable (μ := μ) (fun _ ↦ H) (activityTarget E a i)) :
    CenteredBalances E H := centered_balances E H hH hphysical h hz hx hr hT

end
end MindFormal.A666Repairs
