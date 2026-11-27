import MindFormal.Run.A640Settings.Credit
import MindFormal.Run.A641Practice.ContrastBalance

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
variable {Ω T Λ J : Type*} [MeasurableSpace Ω] {N n : ℕ}
  [Fintype T] [Fintype Λ] [Fintype J]

def twoSlope (up down z : ℝ) := if 0 ≤ z then up*z else down*z
def averageSlope (up down : ℝ) := (up+down)/2
def slopeAsymmetry (up down : ℝ) := (up-down)/(up+down)

theorem two_slope_identity {up down : ℝ} (hu : 0 < up) (hd : 0 < down) (z : ℝ) :
    twoSlope up down z=averageSlope up down*(z+slopeAsymmetry up down*|z|) := by
  have hs : up+down≠0 := (add_pos hu hd).ne'
  unfold twoSlope
  split_ifs with hz
  · rw [abs_of_nonneg hz]
    dsimp only [averageSlope,slopeAsymmetry]
    field_simp
    ring
  · rw [abs_of_neg (lt_of_not_ge hz)]
    dsimp only [averageSlope,slopeAsymmetry]
    field_simp
    ring

def forecastRate (G : PhysicalGlobalData N n T Λ) (b : Fin n) (a : T) (s : ℝ) : ℝ :=
  ∑ j, (G.data.presence (mindTrace (G.state s) j)/G.data.τ a-
    assembledPresenceRate G.data (G.state s) j)*mindValue (G.state s) j b a

theorem residual_forecast (G : PhysicalGlobalData N n T Λ) (b : Fin n) (a : T) (s : ℝ) :
    assembledResidual G.data (G.input s) (G.state s) a b=
      G.data.reward (G.input s) b-forecastRate G b a s := by
  have he j : (assembledPresenceRate G.data (G.state s) j-
      G.data.presence (mindTrace (G.state s) j)/G.data.τ a)*mindValue (G.state s) j b a=
      -((G.data.presence (mindTrace (G.state s) j)/G.data.τ a-
        assembledPresenceRate G.data (G.state s) j)*mindValue (G.state s) j b a) := by ring
  dsimp only [assembledResidual,forecastRate]
  simp_rw [he,Finset.sum_neg_distrib]
  ring

def presenceIntegral (G : PhysicalGlobalData N n T Λ) (i : Fin N) (H : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ s in (0:ℝ)..H, G.data.presence (mindTrace (G.state s) i)*f s

/-- Exact full III accounting. Each element and horizon retains every
forecast summand and its original value innovation. -/
theorem asymmetric_value_path (G : PhysicalGlobalData N n T Λ) (i : Fin N) (b : Fin n) (a : T)
    {H up down : ℝ} (hH : 0 ≤ H) (hu : 0 < up) (hd : 0 < down)
    (hresponse : ∀ z, G.data.response z b=twoSlope up down (z b))
    (hK : IntervalIntegrable (fun s ↦ G.data.presence (mindTrace (G.state s) i)*
      G.data.reward (G.input s) b) volume 0 H)
    (hP : IntervalIntegrable (fun s ↦ G.data.presence (mindTrace (G.state s) i)*
      forecastRate G b a s) volume 0 H)
    (hA : IntervalIntegrable (fun s ↦ G.data.presence (mindTrace (G.state s) i)*
      |assembledResidual G.data (G.input s) (G.state s) a b|) volume 0 H) :
    mindValue (G.state H) i b a-mindValue (G.state 0) i b a=
      G.data.η b*averageSlope up down*
        (presenceIntegral G i H (fun s ↦ G.data.reward (G.input s) b)-
          presenceIntegral G i H (forecastRate G b a)+
          slopeAsymmetry up down*presenceIntegral G i H (fun s ↦
            |assembledResidual G.data (G.input s) (G.state s) a b|))+
      G.driver H.toNNReal (.inr (.inr (.inl (i,b,a)))) := by
  have hp s : A640Settings.credit G i b a s=averageSlope up down*
      (G.data.presence (mindTrace (G.state s) i)*G.data.reward (G.input s) b-
        G.data.presence (mindTrace (G.state s) i)*forecastRate G b a s+
        slopeAsymmetry up down*(G.data.presence (mindTrace (G.state s) i)*
          |assembledResidual G.data (G.input s) (G.state s) a b|)) := by
    dsimp only [A640Settings.credit]
    rw [hresponse,two_slope_identity hu hd]
    have hr := residual_forecast G b a s
    linear_combination G.data.presence (mindTrace (G.state s) i)*averageSlope up down*hr
  have hc : (∫ s in (0:ℝ)..H, A640Settings.credit G i b a s)=averageSlope up down*
      (presenceIntegral G i H (fun s ↦ G.data.reward (G.input s) b)-
        presenceIntegral G i H (forecastRate G b a)+
        slopeAsymmetry up down*presenceIntegral G i H (fun s ↦
          |assembledResidual G.data (G.input s) (G.state s) a b|)) := by
    simp_rw [hp]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hK.sub hP) (hA.const_mul _),
      intervalIntegral.integral_sub hK hP,intervalIntegral.integral_const_mul]
    rfl
  have he := A640Settings.value_credit G i b a hH
  rw [hc] at he
  simpa only [mul_assoc] using he

def presenceDose (E : StateExperiment Ω N n T Λ J) (i : Fin N) (H : ℝ) : ℝ :=
  ∫ ω, presenceIntegral (E.supportHistory ω) i H (fun _ ↦ 1) ∂E.ground.μ

def presenceMean (E : StateExperiment Ω N n T Λ J) (i : Fin N) (H : ℝ)
    (f : ℝ → Ω → ℝ) : ℝ :=
  (∫ ω, presenceIntegral (E.supportHistory ω) i H (fun s ↦ f s ω) ∂E.ground.μ)/presenceDose E i H

def valueInnovation (E : StateExperiment Ω N n T Λ J) (i : Fin N) (b : Fin n) (a : T)
    (t : ℝ≥0) (ω : Ω) : ℝ := (E.supportHistory ω).driver t (.inr (.inr (.inl (i,b,a))))

theorem value_innovation_mean (E : StateExperiment Ω N n T Λ J) (i : Fin N) (b : Fin n) (a : T)
    (hM : Martingale (valueInnovation E i b a) E.ground.filtration E.ground.μ) (H : ℝ≥0) :
    (∫ ω, valueInnovation E i b a H ω ∂E.ground.μ)=0 := by
  let := E.ground.probability
  have hh := hM.setIntegral_eq (i:=0) (j:=H) bot_le MeasurableSet.univ
  simpa only [setIntegral_univ,valueInnovation,PhysicalGlobalData.driver_zero,
    Pi.zero_apply,integral_zero] using hh.symm

def deliveryMean (E : StateExperiment Ω N n T Λ J) (i : Fin N) (b : Fin n) (H : ℝ) :=
  presenceMean E i H (fun s ω ↦ (E.supportHistory ω).data.reward ((E.supportHistory ω).input s) b)
def forecastMean (E : StateExperiment Ω N n T Λ J) (i : Fin N) (b : Fin n) (a : T) (H : ℝ) :=
  presenceMean E i H (fun s ω ↦ forecastRate (E.supportHistory ω) b a s)
def residualMagnitudeMean (E : StateExperiment Ω N n T Λ J) (i : Fin N) (b : Fin n) (a : T) (H : ℝ) :=
  presenceMean E i H (fun s ω ↦ |assembledResidual (E.supportHistory ω).data
    ((E.supportHistory ω).input s) ((E.supportHistory ω).state s) a b|)
def valueChange (E : StateExperiment Ω N n T Λ J) (i : Fin N) (b : Fin n) (a : T) (H : ℝ) (ω : Ω) :=
  mindValue ((E.supportHistory ω).state H) i b a-mindValue ((E.supportHistory ω).state 0) i b a

/-- The source's finite moment and genuine innovation-mean conditions.
No expected writer balance or forecast conclusion is assumed. -/
structure AsymmetricValueData (E : StateExperiment Ω N n T Λ J) (i : Fin N) (b : Fin n) (a : T)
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
  martingale : Martingale (valueInnovation E i b a) E.ground.filtration E.ground.μ

namespace AsymmetricValueData
variable {E : StateExperiment Ω N n T Λ J} {i : Fin N} {b : Fin n} {a : T} {H : ℝ≥0}
  {up down : ℝ} (Q : AsymmetricValueData E i b a H up down)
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
  have hsum := integral_add (hi.const_mul (E.mind.η b*averageSlope up down)) (Q.martingale.integrable H)
  have hsum0 := integral_add (Q.outer_delivery.sub Q.outer_forecast)
    (Q.outer_absolute.const_mul (slopeAsymmetry up down))
  have hsub := integral_sub Q.outer_delivery Q.outer_forecast
  simp only [Pi.add_apply,Pi.sub_apply] at hsum hsum0 hsub
  have hv := integral_congr_ae he
  rw [hsum,integral_const_mul,hsum0,hsub,integral_const_mul,
    value_innovation_mean E i b a Q.martingale H,add_zero] at hv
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

end AsymmetricValueData

end
end MindFormal.A641Practice
