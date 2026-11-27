import MindFormal.Run.A641Practice.ValueBias
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal
variable {Ω T Λ J : Type*} [MeasurableSpace Ω] {N n : ℕ}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- AS4.6 is presence-weighted. The finite transient is charged;
equal laws of the actual entering/outgoing value remove it. The full
forecast, both response slopes and original noise remain in the data. -/
@[clause "23.8" 12]
theorem result_23_8_12_L646 {E : StateExperiment Ω N n T Λ J} {i : Fin N} {b : Fin n} {a : T}
    {H : ℝ≥0} {up down : ℝ} (Q : AsymmetricValueData E i b a H up down) :
    (forecastMean E i b a H=deliveryMean E i b H+
      slopeAsymmetry up down*residualMagnitudeMean E i b a H-
      (∫ ω, valueChange E i b a H ω ∂E.ground.μ)/
        (E.mind.η b*averageSlope up down*presenceDose E i H)) ∧
    (IdentDistrib (fun ω ↦ mindValue ((E.supportHistory ω).state H) i b a)
      (fun ω ↦ mindValue ((E.supportHistory ω).state 0) i b a) E.ground.μ E.ground.μ →
      forecastMean E i b a H=deliveryMean E i b H+
        slopeAsymmetry up down*residualMagnitudeMean E i b a H) := by
  exact ⟨Q.finite_balance,Q.stationary_balance⟩

/-- At matched presence-weighted delivery and absolute residual
statistics, the increment in response asymmetry gives exactly the
increment in stationary forecast bias. No individual value or native
settling claim is inferred. -/
@[clause "23.8" 26]
theorem result_23_8_26_L646 {E₀ E₁ : StateExperiment Ω N n T Λ J} {i : Fin N} {b : Fin n} {a : T}
    {H : ℝ≥0} {up₀ down₀ up₁ down₁ : ℝ}
    (P : AsymmetricValueData E₀ i b a H up₀ down₀)
    (Q : AsymmetricValueData E₁ i b a H up₁ down₁)
    (h₀ : IdentDistrib (fun ω ↦ mindValue ((E₀.supportHistory ω).state H) i b a)
      (fun ω ↦ mindValue ((E₀.supportHistory ω).state 0) i b a) E₀.ground.μ E₀.ground.μ)
    (h₁ : IdentDistrib (fun ω ↦ mindValue ((E₁.supportHistory ω).state H) i b a)
      (fun ω ↦ mindValue ((E₁.supportHistory ω).state 0) i b a) E₁.ground.μ E₁.ground.μ)
    (hdelivery : deliveryMean E₁ i b H=deliveryMean E₀ i b H)
    (hresidual : residualMagnitudeMean E₁ i b a H=residualMagnitudeMean E₀ i b a H) :
    forecastMean E₁ i b a H-forecastMean E₀ i b a H=
      (slopeAsymmetry up₁ down₁-slopeAsymmetry up₀ down₀)*residualMagnitudeMean E₀ i b a H ∧
    (slopeAsymmetry up₀ down₀ < slopeAsymmetry up₁ down₁ →
      0 < residualMagnitudeMean E₀ i b a H → forecastMean E₀ i b a H < forecastMean E₁ i b a H) := by
  have hp := P.stationary_balance h₀
  have hq := Q.stationary_balance h₁
  rw [hdelivery,hresidual] at hq
  constructor
  · rw [hp,hq]; ring
  · intro hχ hA
    nlinarith [mul_pos (sub_pos.mpr hχ) hA]

end
end MindFormal.A641Practice
