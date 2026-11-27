import MindFormal.Example.RetellingSeparation.ValueBounds
import MindFormal.Example.RetellingSeparation.RowBounds
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.RetellingSeparation
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω]
variable (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
  (hG : CompletedEquationGround G) (use : Use) (sourceQuery high : Bool) (ω : Ω)
local notation "ℰ" => experiment s hs G hG use sourceQuery high preparation
local notation "ℛ" => StateExperiment.supportHistory ℰ ω

theorem actual_gain_residual
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) horizon) :
    actualGain (ℛ) t = 1+Saturation.ratio |residual s hs G hG use sourceQuery high ω t| := by
  unfold actualGain
  have hr := full_residual s hs G hG use sourceQuery high ω hω hb t ht
  change 1+Saturation.ratio (abs (abs (assembledResidual (ℛ).data ((ℛ).input t) ((ℛ).state t) ()
    0))) = _
  rw [hr,abs_abs]

theorem residual_initial : residual s hs G hG use sourceQuery high ω 0 = level high := by
  rw [residual_prediction,valuePrediction_zero]
  ring

theorem actual_gain_initial
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance) :
    actualGain (ℛ) 0 = if high then 5/3 else 3/2 := by
  rw [actual_gain_residual s hs G hG use sourceQuery high ω hω hb 0 (by norm_num),
    residual_initial]
  cases high <;> norm_num [level,Saturation.ratio]

theorem ordinary_residual_one
    (hω : (experiment s hs G hG use sourceQuery false
      preparation).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(StateExperiment.supportHistory
      (experiment s hs G hG use sourceQuery false preparation) ω).driver t c| ≤
        innovationAllowance) :
    residual s hs G hG use sourceQuery false ω 1 < 7/18 := by
  have he := abs_lt.mp (residual_error s hs G hG use sourceQuery false ω hω hb 1 (by norm_num
    [horizon]))
  have hL : 1 ≤ valueRate := by unfold valueRate; nlinarith [sq_nonneg epsilon]
  have he1 : Real.exp (-valueRate) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
  have hexp : Real.exp (-1) < (3/8:ℝ) := by
    rw [Real.exp_neg]
    have hh : (1/Real.exp 1) < (3/8:ℝ) := by
      apply (one_div_lt (Real.exp_pos _) (by norm_num : (0:ℝ) < 3/8)).mpr
      norm_num
      nlinarith [Real.exp_one_gt_d9]
    simpa only [one_div] using hh
  have hfrac : 0 ≤ (1/100:ℝ)/valueRate ∧ (1/100:ℝ)/valueRate ≤ 1/100 := by
    constructor
    · exact div_nonneg (by norm_num) valueRate_pos.le
    · exact (div_le_iff₀ valueRate_pos).mpr (by linarith)
  have hbar : rampResidual valueRate (level false) (1/100) 1 ≤ (77/200:ℝ) := by
    have ha : 0 ≤ 1-(1/100:ℝ)/valueRate := by linarith
    have hmul := mul_le_mul_of_nonneg_left (he1.trans hexp.le) ha
    unfold rampResidual
    norm_num [level,mul_one]
    nlinarith [Real.exp_pos (-valueRate)]
  have hsmall : 4*innovationAllowance < (1/1000:ℝ) := by
    norm_num [innovationAllowance,epsilon]
  linarith [he.2]

theorem ordinary_gain_one
    (hω : (experiment s hs G hG use sourceQuery false
      preparation).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(StateExperiment.supportHistory
      (experiment s hs G hG use sourceQuery false preparation) ω).driver t c| ≤
        innovationAllowance) :
    actualGain (StateExperiment.supportHistory
      (experiment s hs G hG use sourceQuery false preparation) ω) 1 < 32/25 := by
  have hpos := residual_positive s hs G hG use sourceQuery false ω hω hb 1 (by norm_num [horizon])
  have hbound := ordinary_residual_one s hs G hG use sourceQuery ω hω hb
  rw [actual_gain_residual s hs G hG use sourceQuery false ω hω hb 1 (by norm_num [horizon]),
    abs_of_pos (by linarith : 0 < residual s hs G hG use sourceQuery false ω 1)]
  have hratio := Saturation.ratio_strictMono
    (show residual s hs G hG use sourceQuery false ω 1 ∈ Ici 0 from
      (show (0:ℝ) < 9/1000 by norm_num).trans hpos |>.le)
    (show (7/18:ℝ) ∈ Ici 0 by norm_num) hbound
  norm_num [Saturation.ratio] at hratio
  unfold Saturation.ratio
  linarith

/-- S30 is an exact identity, with synchronous original value innovations.
The two worlds and their ordinary detail streams may otherwise differ. -/
theorem high_low_residual_difference (lowUse highUse : Use) (sourceQuery : Bool)
    (hlo : (experiment s hs G hG lowUse sourceQuery false
      preparation).own.data.toPhysicalNoiseData.Good ω)
    (hhi : (experiment s hs G hG highUse sourceQuery true
      preparation).own.data.toPhysicalNoiseData.Good ω)
    (blo : ∀ t ≤ horizon, ∀ c, |(StateExperiment.supportHistory
      (experiment s hs G hG lowUse sourceQuery false preparation) ω).driver t c| ≤
        innovationAllowance)
    (bhi : ∀ t ≤ horizon, ∀ c, |(StateExperiment.supportHistory
      (experiment s hs G hG highUse sourceQuery true preparation) ω).driver t c| ≤
        innovationAllowance)
    (hnoise : ∀ t ∈ Icc (0 : ℝ) horizon,
      valueNoise s hs G hG highUse sourceQuery true ω t =
        valueNoise s hs G hG lowUse sourceQuery false ω t)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) horizon) :
    residual s hs G hG highUse sourceQuery true ω t-
      residual s hs G hG lowUse sourceQuery false ω t = Real.exp (-valueRate*t) := by
  rw [residual_representation s hs G hG highUse sourceQuery true ω hhi bhi t ht,
    residual_representation s hs G hG lowUse sourceQuery false ω hlo blo t ht,
    hnoise t ht]
  have hi : (∫ u in (0:ℝ)..t, Real.exp (-valueRate*(t-u))*
      valueNoise s hs G hG highUse sourceQuery true ω u) =
      ∫ u in (0:ℝ)..t, Real.exp (-valueRate*(t-u))*
        valueNoise s hs G hG lowUse sourceQuery false ω u := by
    apply intervalIntegral.integral_congr_Ioo_of_le ht.1
    intro u hu
    dsimp only
    rw [hnoise u ⟨hu.1.le,hu.2.le.trans ht.2⟩]
  rw [hi]
  unfold rampResidual
  simp only [level,Bool.false_eq_true,ite_false,ite_true]
  ring

theorem high_low_gain_strict (lowUse highUse : Use) (sourceQuery : Bool)
    (hlo : (experiment s hs G hG lowUse sourceQuery false
      preparation).own.data.toPhysicalNoiseData.Good ω)
    (hhi : (experiment s hs G hG highUse sourceQuery true
      preparation).own.data.toPhysicalNoiseData.Good ω)
    (blo : ∀ t ≤ horizon, ∀ c, |(StateExperiment.supportHistory
      (experiment s hs G hG lowUse sourceQuery false preparation) ω).driver t c| ≤
        innovationAllowance)
    (bhi : ∀ t ≤ horizon, ∀ c, |(StateExperiment.supportHistory
      (experiment s hs G hG highUse sourceQuery true preparation) ω).driver t c| ≤
        innovationAllowance)
    (hnoise : ∀ t ∈ Icc (0 : ℝ) horizon,
      valueNoise s hs G hG highUse sourceQuery true ω t =
        valueNoise s hs G hG lowUse sourceQuery false ω t)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) horizon) :
    actualGain (StateExperiment.supportHistory
      (experiment s hs G hG lowUse sourceQuery false preparation) ω) t <
      actualGain (StateExperiment.supportHistory
        (experiment s hs G hG highUse sourceQuery true preparation) ω) t := by
  have hl := residual_positive s hs G hG lowUse sourceQuery false ω hlo blo t ht
  have hh := residual_positive s hs G hG highUse sourceQuery true ω hhi bhi t ht
  have hdiff := high_low_residual_difference s hs G hG ω lowUse highUse sourceQuery
    hlo hhi blo bhi hnoise t ht
  have hlt : residual s hs G hG lowUse sourceQuery false ω t <
      residual s hs G hG highUse sourceQuery true ω t := by linarith [Real.exp_pos (-valueRate*t)]
  rw [actual_gain_residual s hs G hG lowUse sourceQuery false ω hlo blo t ht,
    actual_gain_residual s hs G hG highUse sourceQuery true ω hhi bhi t ht,
    abs_of_pos (by linarith : 0 < residual s hs G hG lowUse sourceQuery false ω t),
    abs_of_pos (by linarith : 0 < residual s hs G hG highUse sourceQuery true ω t)]
  have hl0 : residual s hs G hG lowUse sourceQuery false ω t ∈ Ici 0 := by
    exact ((show (0:ℝ) < 9/1000 by norm_num).trans hl).le
  have hh0 : residual s hs G hG highUse sourceQuery true ω t ∈ Ici 0 := by
    exact ((show (0:ℝ) < 9/1000 by norm_num).trans hh).le
  linarith [Saturation.ratio_strictMono hl0 hh0 hlt]

end
end MindFormal.RetellingSeparation
