import MindFormal.Run.A617Choice.NativeValueIntegral
import MindTag

set_option linter.style.header false

namespace MindFormal.A617Choice
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- 16.26.2, DW6.1 on the original finite-source complete experiment.
The stated identity-k component alone is linearized. The endogenous
loss is eta*C*(C/tau-dot C), with the actual canonical D4 presence rate.
The original stopped rows define valueForwardIntegral by localized L²
Itô integrals with predictable bounded forward factors; their bounds
exhaust each horizon. Its parts identity is proved, not supplied. The
initial bank, baseline/event delivery and every other valued content
remain in this pathwise formula. W/v have no physical regulator; activity
retains its physical zero reflection and all native clocks/receipts.
No closed evolution, equal-rate reduction or expectation is claimed. -/
@[clause "16.26" 2]
theorem result_16_26_2_L621
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (boundary : A648CenteredOccupation.NativeBoundaries E)
    (a : A) (i : Fin (N a)) (b : Fin (n a)) (v : V a)
    (identity : ∀ δ, (E.observed.member a).response δ b = δ b)
    (d₀ d₁ : ℝ) (event : ℝ≥0 → Ω → ℝ)
    (delivery : ∀ t ω, (E.observed.member a).drift.reward (E.observed.input t ω a) b =
      d₀ + d₁ * event t ω) :
    ∀ᵐ ω ∂μ, ∀ k : ℕ, ∀ t : ℝ≥0, t ≤ (E.equations.window k).time ω →
      valueCurve E a i b v ω t =
        Real.exp (-∫ s in (0 : ℝ)..(t : ℝ), valueLoss E a i b v ω s) *
          (valueCurve E a i b v ω 0 +
            (∫ s in (0 : ℝ)..(t : ℝ),
              Real.exp (∫ u in (0 : ℝ)..s, valueLoss E a i b v ω u) *
                ((E.observed.member a).η b * presence E a i s.toNNReal ω *
                  (d₀ + d₁ * event s.toNNReal ω + otherContent E a i b v s.toNNReal ω))) +
            valueForwardIntegral E a i b v k t ω) := by
  have he : ∀ ω, valueForce E a i b v ω = fun s ↦
      (E.observed.member a).η b * presence E a i s.toNNReal ω *
        (d₀ + d₁ * event s.toNNReal ω + otherContent E a i b v s.toNNReal ω) := by
    intro ω
    funext s
    exact congrArg (fun z ↦ (E.observed.member a).η b * presence E a i s.toNNReal ω *
      (z + otherContent E a i b v s.toNNReal ω)) (delivery s.toNNReal ω)
  simpa only [he] using native_value_integrating_factor E boundary a i b v identity

end
end MindFormal.A617Choice
