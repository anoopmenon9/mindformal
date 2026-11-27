import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.Values
import MindFormal.Tools.RetellingSeparation.LinearRamp
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.RetellingSeparation.Symmetric
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

def valueRate : ℝ := 1+2*epsilon^2

theorem valueRate_pos : 0 < valueRate := by
  unfold valueRate
  positivity

variable {Ω : Type*} [MeasurableSpace Ω]
variable (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
  (hG : CompletedEquationGround G) (use : Use) (sourceQuery high : Bool) (ω : Ω)

local notation "ℰ" => experiment s hs G hG use sourceQuery high preparation
local notation "ℛ" => StateExperiment.supportHistory ℰ ω

def valuePrediction (t : ℝ) : ℝ :=
  (ℛ).v t cue 0 ()+epsilon*(ℛ).v t original 0 ()+epsilon*(ℛ).v t replacement 0 ()

def valueNoise (t : ℝ) : ℝ :=
  (ℛ).driver t.toNNReal (.inr (.inr (.inl (cue,0,()))))+
    epsilon*(ℛ).driver t.toNNReal (.inr (.inr (.inl (original,0,()))))+
    epsilon*(ℛ).driver t.toNNReal (.inr (.inr (.inl (replacement,0,()))))

theorem valuePrediction_continuous :
    Continuous (valuePrediction s hs G hG use sourceQuery high ω) := by
  have hv (i : Contents) : Continuous (fun t ↦ (ℛ).v t i 0 ()) := by
    change Continuous (fun t : ℝ ↦ (ℛ).state t (.inr (.inr (.inl (i,0,())))))
    exact (continuous_apply _).comp (ℛ).state.continuous
  exact ((hv cue).add ((hv original).const_mul epsilon)).add
    ((hv replacement).const_mul epsilon)

theorem valueNoise_continuous : Continuous (valueNoise s hs G hG use sourceQuery high ω) := by
  have hd c : Continuous (fun t : ℝ ↦ (ℛ).driver t.toNNReal c) :=
    (continuous_apply c).comp ((ℛ).driver.continuous.comp (by fun_prop))
  exact ((hd _).add ((hd _).const_mul epsilon)).add ((hd _).const_mul epsilon)

theorem valueNoise_zero : valueNoise s hs G hG use sourceQuery high ω 0 = 0 := by
  simp [valueNoise,(ℛ).driver_zero]

theorem valuePrediction_zero : valuePrediction s hs G hG use sourceQuery high ω 0 = 0 := by
  unfold valuePrediction PhysicalGlobalData.v
  rw [experiment_initial]
  norm_num [mindValue,preparation,preparedState,initialValue,cue,event,original,replacement]

theorem residual_prediction (t : ℝ) : residual s hs G hG use sourceQuery high ω t =
    level high+t/100-valuePrediction s hs G hG use sourceQuery high ω t := by
  unfold residual valuePrediction
  ring

theorem valuePrediction_integral
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) horizon) :
    valuePrediction s hs G hG use sourceQuery high ω t =
      valueRate*(∫ u in (0:ℝ)..t, residual s hs G hG use sourceQuery high ω u)+
        valueNoise s hs G hG use sourceQuery high ω t := by
  have hc := values_integral s hs G hG use sourceQuery high ω hω hb t ht cue
  have hd := values_integral s hs G hG use sourceQuery high ω hω hb t ht original
  have hbb := values_integral s hs G hG use sourceQuery high ω hω hb t ht replacement
  norm_num [preparedPresence,initialValue,cue,event,original,replacement] at hc hd hbb
  unfold valuePrediction valueNoise valueRate
  dsimp only [cue,original,replacement]
  rw [hc,hd,hbb]
  ring

theorem valuePrediction_convolution
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) horizon) :
    valuePrediction s hs G hG use sourceQuery high ω t =
      expConv valueRate 0 (fun u ↦ level high+u/100-
        valueNoise s hs G hG use sourceQuery high ω u) t+
        valueNoise s hs G hG use sourceQuery high ω t := by
  have he := damped_history_from_origin valueRate_pos ht.1
    (valuePrediction s hs G hG use sourceQuery high ω)
    (valueNoise s hs G hG use sourceQuery high ω)
    (fun u ↦ level high+u/100)
    (valuePrediction_continuous s hs G hG use sourceQuery high ω).continuousOn
    (valueNoise_continuous s hs G hG use sourceQuery high ω).continuousOn
    (valueNoise_zero s hs G hG use sourceQuery high ω)
    ((by fun_prop : Continuous (fun u : ℝ ↦ level high+u/100)).intervalIntegrable _ _) ?_
  · simpa only [valuePrediction_zero] using he
  · intro u hu
    rw [valuePrediction_integral s hs G hG use sourceQuery high ω hω hb u
      ⟨hu.1,hu.2.trans ht.2⟩,valuePrediction_zero]
    simp_rw [← residual_prediction]
    rw [intervalIntegral.integral_const_mul,zero_add]

theorem residual_representation
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) horizon) :
    residual s hs G hG use sourceQuery high ω t =
      rampResidual valueRate (level high) (1/100) t-
        valueNoise s hs G hG use sourceQuery high ω t+
        valueRate*(∫ u in (0:ℝ)..t, Real.exp (-valueRate*(t-u))*
          valueNoise s hs G hG use sourceQuery high ω u) := by
  have hn := valueNoise_continuous s hs G hG use sourceQuery high ω
  have hk : Continuous (fun u : ℝ ↦ level high+u/100) := by fun_prop
  have hexp : Continuous (fun u : ℝ ↦ Real.exp (valueRate*u)) := by fun_prop
  have hh : expConv valueRate 0 (fun u ↦ level high+u/100-
      valueNoise s hs G hG use sourceQuery high ω u) t =
      expConv valueRate 0 (fun u ↦ level high+u/100) t-
        expConv valueRate 0 (valueNoise s hs G hG use sourceQuery high ω) t := by
    unfold expConv
    simp_rw [mul_sub]
    have hki : IntervalIntegrable
        (fun u : ℝ ↦ Real.exp (valueRate*u)*(level high+u/100)) volume 0 t :=
      (hexp.mul hk).intervalIntegrable _ _
    have hni : IntervalIntegrable
        (fun u : ℝ ↦ Real.exp (valueRate*u)*valueNoise s hs G hG use sourceQuery high ω u)
        volume 0 t := (hexp.mul hn).intervalIntegrable _ _
    have hsub := intervalIntegral.integral_sub hki hni
    rw [hsub]
    ring
  rw [residual_prediction,valuePrediction_convolution s hs G hG use sourceQuery high ω hω hb t
    ht,hh]
  have hr := ramp_convolution valueRate_pos ht.1 (level high) (1/100)
  have hr' : expConv valueRate 0 (fun u ↦ level high+u/100) t =
      level high+t/100-rampResidual valueRate (level high) (1/100) t := by
    simpa only [one_div,div_eq_mul_inv,mul_comm,one_mul] using hr
  rw [hr',expConv_eq]
  ring

end
end MindFormal.RetellingSeparation.Symmetric
