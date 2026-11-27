import MindFormal.Run.A641Practice.ValueBias

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A666Repairs
noncomputable section
open Set MeasureTheory ProbabilityTheory A641Practice
open scoped NNReal BigOperators
variable {Ω T Λ J : Type*} [MeasurableSpace Ω] {N n : ℕ}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- The source's finite moment and genuine innovation-mean conditions.
No expected writer balance or forecast conclusion is assumed. -/
structure HorizonValueData (E : StateExperiment Ω N n T Λ J) (i : Fin N) (b : Fin n) (a : T)
    (H : ℝ≥0) (up down : ℝ) : Prop where
  rate_positive : 0 < E.mind.η b
  up_positive : 0 < up
  down_positive : 0 < down
  dose_positive : 0 < presenceDose E i H
  response : ∀ z, E.mind.response z b=twoSlope up down (z b)
  time_delivery : ∀ᵐ ω ∂E.ground.μ, IntervalIntegrable (fun s ↦
    (E.supportHistory ω).data.presence (mindTrace ((E.supportHistory ω).state s) i)*
      (E.supportHistory ω).data.reward ((E.supportHistory ω).input s) b) volume 0 H
  time_forecast : ∀ᵐ ω ∂E.ground.μ, IntervalIntegrable (fun s ↦
    (E.supportHistory ω).data.presence (mindTrace ((E.supportHistory ω).state s) i)*
      forecastRate (E.supportHistory ω) b a s) volume 0 H
  time_absolute : ∀ᵐ ω ∂E.ground.μ, IntervalIntegrable (fun s ↦
    (E.supportHistory ω).data.presence (mindTrace ((E.supportHistory ω).state s) i)*
      |assembledResidual (E.supportHistory ω).data ((E.supportHistory ω).input s)
        ((E.supportHistory ω).state s) a b|) volume 0 H
  outer_delivery : Integrable (fun ω ↦ presenceIntegral (E.supportHistory ω) i H
    (fun s ↦ (E.supportHistory ω).data.reward ((E.supportHistory ω).input s) b)) E.ground.μ
  outer_forecast : Integrable (fun ω ↦ presenceIntegral (E.supportHistory ω) i H
    (forecastRate (E.supportHistory ω) b a)) E.ground.μ
  outer_absolute : Integrable (fun ω ↦ presenceIntegral (E.supportHistory ω) i H
    (fun s ↦ |assembledResidual (E.supportHistory ω).data ((E.supportHistory ω).input s)
      ((E.supportHistory ω).state s) a b|)) E.ground.μ
  initial : Integrable (fun ω ↦ mindValue ((E.supportHistory ω).state 0) i b a) E.ground.μ
  innovation : Integrable (valueInnovation E i b a H) E.ground.μ
  zero : (∫ ω, valueInnovation E i b a H ω ∂E.ground.μ)=0

namespace HorizonValueData
variable {E : StateExperiment Ω N n T Λ J} {i : Fin N} {b : Fin n} {a : T} {H : ℝ≥0}
  {up down : ℝ} (Q : HorizonValueData E i b a H up down)
include Q

theorem finite_balance :
    forecastMean E i b a H=deliveryMean E i b H+
      slopeAsymmetry up down*residualMagnitudeMean E i b a H-
      (∫ ω, valueChange E i b a H ω ∂E.ground.μ)/
        (E.mind.η b*averageSlope up down*presenceDose E i H) := by
  have he : valueChange E i b a H =ᵐ[E.ground.μ] fun ω ↦
      E.mind.η b*averageSlope up down*
        (presenceIntegral (E.supportHistory ω) i H (fun s ↦
            (E.supportHistory ω).data.reward ((E.supportHistory ω).input s) b)-
          presenceIntegral (E.supportHistory ω) i H (forecastRate (E.supportHistory ω) b a)+
          slopeAsymmetry up down*presenceIntegral (E.supportHistory ω) i H (fun s ↦
            |assembledResidual (E.supportHistory ω).data ((E.supportHistory ω).input s)
              ((E.supportHistory ω).state s) a b|))+
        valueInnovation E i b a H ω := by
    filter_upwards [Q.time_delivery,Q.time_forecast,Q.time_absolute] with ω hK hP hA
    have hη : (E.supportHistory ω).data.η = E.mind.η := rfl
    have hpath := asymmetric_value_path (E.supportHistory ω) i b a H.coe_nonneg
      Q.up_positive Q.down_positive Q.response hK hP hA
    rw [hη] at hpath
    simpa only [valueChange,valueInnovation,Real.toNNReal_coe] using hpath
  have hi := (Q.outer_delivery.sub Q.outer_forecast).add
    (Q.outer_absolute.const_mul (slopeAsymmetry up down))
  have hsum := integral_add (hi.const_mul (E.mind.η b*averageSlope up down)) Q.innovation
  have hsum0 := integral_add (Q.outer_delivery.sub Q.outer_forecast)
    (Q.outer_absolute.const_mul (slopeAsymmetry up down))
  have hsub := integral_sub Q.outer_delivery Q.outer_forecast
  simp only [Pi.add_apply,Pi.sub_apply] at hsum hsum0 hsub
  have hv := integral_congr_ae he
  rw [hsum,integral_const_mul,hsum0,hsub,integral_const_mul,
    Q.zero,add_zero] at hv
  have hb : averageSlope up down≠0 := (show 0 < averageSlope up down by
    dsimp only [averageSlope]; exact div_pos (add_pos Q.up_positive Q.down_positive) (by norm_num)).ne'
  dsimp only [forecastMean,deliveryMean,residualMagnitudeMean,presenceMean]
  field_simp [Q.dose_positive.ne',Q.rate_positive.ne',hb]
  nlinarith only [hv]

theorem stationary_balance
    (hstat : IdentDistrib (fun ω ↦ mindValue ((E.supportHistory ω).state H) i b a)
      (fun ω ↦ mindValue ((E.supportHistory ω).state 0) i b a) E.ground.μ E.ground.μ) :
    forecastMean E i b a H=deliveryMean E i b H+
      slopeAsymmetry up down*residualMagnitudeMean E i b a H := by
  have he : (∫ ω, valueChange E i b a H ω ∂E.ground.μ)=0 := by
    unfold valueChange
    rw [integral_sub (hstat.integrable_iff.mpr Q.initial) Q.initial,hstat.integral_eq,sub_self]
  simpa only [he,zero_div,sub_zero] using Q.finite_balance

end HorizonValueData

end
end MindFormal.A666Repairs
