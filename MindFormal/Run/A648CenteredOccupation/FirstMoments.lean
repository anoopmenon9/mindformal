import MindFormal.Run.A617Market.Occupation
import MindFormal.Tools.GroupsWorld.StochasticMean

set_option linter.style.header false

/-! PM1's first-moment stopping passage on the same original complete experiment.
The stopped variables below include the actual endpoint, full drift and physical
push. Their original-row representations and zero means are proved, not supplied.
Only the printed passage of stopped expectations is a new hold; no second moment
of the actual encounter innovation, endpoint or writer is assumed. -/

namespace MindFormal.A648CenteredOccupation
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter GroupsWorld ItoFiltration A617Market
open CountableScopeRepair.CompleteProjection
open scoped NNReal Topology

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- The actual full coordinate remainder at an installed original stopping time.
In particular its finite variation subtracts both native drift and physical push. -/
def stoppedInnovation (a : A)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) (k : ℕ) (ω : Ω) : ℝ :=
  coordinateInnovation E a c ((E.equations.window k).time ω) ω

/-- Identify each actual stopped remainder with its checked original-source row. -/
theorem stoppedInnovation_row (a : A)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) (k : ℕ) :
    stoppedInnovation E a c k =ᵐ[μ]
      fun ω ↦ rowCont hB k ((E.equations.window k).rows a c) k ω := by
  filter_upwards [window_innovation E k] with ω hω
  simpa only [stoppedInnovation, min_eq_right ((E.equations.window k).time_le ω)]
    using hω a k le_rfl c

theorem stoppedInnovation_integrable (a : A)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) (k : ℕ) :
    Integrable (stoppedInnovation E a c k) μ :=
  ((rowCont_martingale hB k ((E.equations.window k).rows a c)).integrable k).congr
    (stoppedInnovation_row E a c k).symm

theorem stoppedInnovation_mean (a : A)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) (k : ℕ) :
    (∫ ω, stoppedInnovation E a c k ω ∂μ) = 0 := by
  rw [integral_congr_ae (stoppedInnovation_row E a c k)]
  exact rowCont_integral_zero hB k k ((E.equations.window k).rows a c)

/-- PM1 §2's stopped-expectation hold, for this experiment, coordinate and actual
finite encounter duration. The sampling indices select installed original windows;
their integrability and zero means follow from the preceding checked theorems.
The limit is the actual endpoint-minus-initial-minus-full-drift-minus-push
innovation, not an auxiliary centered variable or a reference-path remainder. -/
structure FirstMomentUnstopping (τ : Ω → ℝ≥0) (a : A)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) where
  sample : ℕ → ℕ
  expectation_limit : Tendsto
    (fun k ↦ ∫ ω, stoppedInnovation E a c (sample k) ω ∂μ) atTop
    (𝓝 (∫ ω, coordinateInnovation E a c (τ ω) ω ∂μ))

/-- Take the printed limit only after deriving every stopped original mean. -/
theorem innovation_mean_zero (τ : Ω → ℝ≥0) (a : A)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a))
    (h : FirstMomentUnstopping E τ a c) :
    (∫ ω, coordinateInnovation E a c (τ ω) ω ∂μ) = 0 := by
  have hlimit := h.expectation_limit
  simp only [stoppedInnovation_mean] at hlimit
  exact tendsto_nhds_unique hlimit tendsto_const_nhds

theorem innovationRate_zero (τ : Ω → ℝ≥0) (a : A)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a))
    (h : FirstMomentUnstopping E τ a c) : innovationRate E τ a c = 0 := by
  rw [innovationRate, innovation_mean_zero E τ a c h, zero_div]

/-- The complete centered balance, with the actual physical push retained. -/
theorem centered_balance (τ : Ω → ℝ≥0) (a : A)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a))
    (h : StationaryCoordinate E τ a c) (passage : FirstMomentUnstopping E τ a c) :
    occupation (μ := μ) τ (fun t ω ↦ writer E a t ω c) + pushRate E τ a c = 0 :=
  occupation_balance_centered E τ a c h.initial h.drift h.push h.innovation
    (innovation_mean_zero E τ a c passage) h.law

end
end MindFormal.A648CenteredOccupation
