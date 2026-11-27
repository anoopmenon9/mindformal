import MindFormal.Run.A666Repairs.ValueHorizon
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A666Repairs
noncomputable section
open MeasureTheory ProbabilityTheory A641Practice
open scoped NNReal
variable {Ω T Λ J : Type*} [MeasurableSpace Ω] {N n : ℕ}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- P: AS4.6's presence-weighted value/forecast identity.
H: An admitted native experiment, two positive response
slopes, positive learning rate and presence dose, and
the stated integrable full delivery, forecast and
absolute residual terms. The actual value innovation
is integrable with zero integral at this horizon H.
C: The finite forecast includes its transient expected
value increment. Equal entering/outgoing value laws
remove that transient, giving the stationary bias.
The full vector forecast and both slopes are retained. -/
@[clause "23.8" 12]
theorem result_23_8_12_L667 {E : StateExperiment Ω N n T Λ J} {i : Fin N} {b : Fin n} {a : T}
    {H : ℝ≥0} {up down : ℝ} (Q : HorizonValueData E i b a H up down) :
    (forecastMean E i b a H=deliveryMean E i b H+
      slopeAsymmetry up down*residualMagnitudeMean E i b a H-
      (∫ ω, valueChange E i b a H ω ∂E.ground.μ)/
        (E.mind.η b*averageSlope up down*presenceDose E i H)) ∧
    (IdentDistrib (fun ω ↦ mindValue ((E.supportHistory ω).state H) i b a)
      (fun ω ↦ mindValue ((E.supportHistory ω).state 0) i b a) E.ground.μ E.ground.μ →
      forecastMean E i b a H=deliveryMean E i b H+
        slopeAsymmetry up down*residualMagnitudeMean E i b a H) := by
  exact ⟨Q.finite_balance,Q.stationary_balance⟩

/-- P: AS4.6's two-process stationary bias comparison.
H: Each native process has its own finite Brownian
ground, horizon accounting, integrable zero-mean
actual innovation and equal endpoint value laws.
Their presence-weighted delivery and absolute
residual statistics match.
C: The forecast difference is the response-asymmetry
increment times the common absolute residual mean.
A positive asymmetry increment and positive residual
mean give a strictly larger forecast. These are
aggregate presence-weighted forecasts of supplied
stationary processes, with no settling assertion. -/
@[clause "23.8" 26]
theorem result_23_8_26_L667 {Ω₀ Ω₁ J₀ J₁ : Type*}
    [MeasurableSpace Ω₀] [MeasurableSpace Ω₁] [Fintype J₀] [Fintype J₁]
    {E₀ : StateExperiment Ω₀ N n T Λ J₀} {E₁ : StateExperiment Ω₁ N n T Λ J₁}
    {i : Fin N} {b : Fin n} {a : T}
    {H₀ H₁ : ℝ≥0} {up₀ down₀ up₁ down₁ : ℝ}
    (P : HorizonValueData E₀ i b a H₀ up₀ down₀)
    (Q : HorizonValueData E₁ i b a H₁ up₁ down₁)
    (h₀ : IdentDistrib (fun ω ↦ mindValue ((E₀.supportHistory ω).state H₀) i b a)
      (fun ω ↦ mindValue ((E₀.supportHistory ω).state 0) i b a) E₀.ground.μ E₀.ground.μ)
    (h₁ : IdentDistrib (fun ω ↦ mindValue ((E₁.supportHistory ω).state H₁) i b a)
      (fun ω ↦ mindValue ((E₁.supportHistory ω).state 0) i b a) E₁.ground.μ E₁.ground.μ)
    (hdelivery : deliveryMean E₁ i b H₁=deliveryMean E₀ i b H₀)
    (hresidual : residualMagnitudeMean E₁ i b a H₁=residualMagnitudeMean E₀ i b a H₀) :
    forecastMean E₁ i b a H₁-forecastMean E₀ i b a H₀=
      (slopeAsymmetry up₁ down₁-slopeAsymmetry up₀ down₀)*residualMagnitudeMean E₀ i b a H₀ ∧
    (slopeAsymmetry up₀ down₀ < slopeAsymmetry up₁ down₁ →
      0 < residualMagnitudeMean E₀ i b a H₀ → forecastMean E₀ i b a H₀ < forecastMean E₁ i b a H₁) := by
  have hp := P.stationary_balance h₀
  have hq := Q.stationary_balance h₁
  rw [hdelivery,hresidual] at hq
  constructor
  · rw [hp,hq]; ring
  · intro hχ hA
    nlinarith [mul_pos (sub_pos.mpr hχ) hA]

end
end MindFormal.A666Repairs
