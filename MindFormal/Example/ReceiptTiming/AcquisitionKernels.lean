import MindFormal.Example.ReceiptTiming.World
import MindFormal.Tools.ReceiptTiming.Weights
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceiptTiming
noncomputable section
open Set MeasureTheory Filter
open scoped Topology

def trainingX (t : ℝ) : ℝ := 2/5*(1-Real.exp (-t))
def trainingC (t : ℝ) : ℝ := 2/5*(1-(1+t)*Real.exp (-t))
def washoutX (t : ℝ) : ℝ := 2/5*Real.exp (-t)
def washoutC (t : ℝ) : ℝ := 2/5*(1+t)*Real.exp (-t)
def washoutEnergy (t : ℝ) : ℝ :=
  1/5-(2*t^2+6*t+5)/25*Real.exp (-2*t)

theorem training_zero : trainingX 0=0 ∧ trainingC 0=0 := by
  norm_num [trainingX,trainingC]

theorem trainingX_deriv (t : ℝ) : HasDerivAt trainingX (2/5-trainingX t) t := by
  convert (((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).const_sub 1).const_mul
    (2/5:ℝ) using 1 <;> (try funext s) <;> dsimp [trainingX]
  all_goals ring

theorem trainingC_deriv (t : ℝ) : HasDerivAt trainingC (trainingX t-trainingC t) t := by
  convert (((((hasDerivAt_id t).const_add 1).mul
    ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t))).const_sub 1).const_mul
      (2/5:ℝ)) using 1 <;> (try funext s) <;> dsimp [trainingC,trainingX]
  all_goals ring

theorem washoutX_deriv (t : ℝ) : HasDerivAt washoutX (-washoutX t) t := by
  convert (((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).const_mul
    (2/5:ℝ)) using 1 <;> (try funext s) <;> dsimp [washoutX]
  all_goals ring

theorem washoutC_deriv (t : ℝ) : HasDerivAt washoutC (washoutX t-washoutC t) t := by
  convert ((((hasDerivAt_id t).const_add 1).const_mul (2/5:ℝ)).mul
    ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t))) using 1 <;>
    (try funext s) <;> dsimp [washoutC,washoutX]
  all_goals ring

theorem washoutEnergy_deriv (t : ℝ) :
    HasDerivAt washoutEnergy ((washoutC t)^2) t := by
  have he := (Real.hasDerivAt_exp (-2*t)).comp t ((hasDerivAt_id t).const_mul (-2:ℝ))
  have hp := (((((hasDerivAt_id t).pow 2).const_mul (2:ℝ)).add
    ((hasDerivAt_id t).const_mul (6:ℝ))).add_const 5).div_const 25
  convert ((hp.mul he).const_sub (1/5:ℝ)) using 1
  · rfl
  · dsimp [washoutC]
    have hex : Real.exp (-t)^2=Real.exp (-2*t) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [mul_pow,hex]
    ring

theorem washout_energy_integral (t : ℝ) :
    (∫ s in (0:ℝ)..t,(washoutC s)^2)=washoutEnergy t := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ washoutEnergy_deriv s)
    (show IntervalIntegrable (fun s ↦ (washoutC s)^2) volume 0 t from
      (by unfold washoutC; fun_prop : Continuous (fun s ↦ (washoutC s)^2)).intervalIntegrable _ _)
  convert h using 1
  norm_num [washoutEnergy]

theorem training_limits :
    Tendsto trainingX atTop (𝓝 (2/5)) ∧ Tendsto trainingC atTop (𝓝 (2/5)) := by
  have he := Real.tendsto_exp_neg_atTop_nhds_zero
  have ht := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have hp : Tendsto (fun t : ℝ ↦ (1+t)*Real.exp (-t)) atTop (𝓝 0) := by
    convert he.add ht using 1 <;> simp [add_mul]
  constructor
  · change Tendsto (fun t : ℝ ↦ 2/5*(1-Real.exp (-t))) atTop (𝓝 (2/5))
    simpa only [sub_zero,mul_one] using
      ((tendsto_const_nhds (x:=(1:ℝ))).sub he).const_mul (2/5:ℝ)
  · change Tendsto (fun t : ℝ ↦ 2/5*(1-(1+t)*Real.exp (-t))) atTop (𝓝 (2/5))
    simpa only [sub_zero,mul_one] using
      ((tendsto_const_nhds (x:=(1:ℝ))).sub hp).const_mul (2/5:ℝ)

theorem washout_limits :
    Tendsto washoutX atTop (𝓝 0) ∧ Tendsto washoutC atTop (𝓝 0) ∧
      Tendsto washoutEnergy atTop (𝓝 (1/5)) := by
  have he := Real.tendsto_exp_neg_atTop_nhds_zero
  have h₁ := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h₂ := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
  have he₂ : Tendsto (fun t : ℝ ↦ Real.exp (-2*t)) atTop (𝓝 0) :=
    he.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<2)) |>.congr
      (fun t ↦ by simp only [Function.comp_apply,id_eq]; congr 1; ring)
  have hp₁ : Tendsto (fun t : ℝ ↦ t*Real.exp (-2*t)) atTop (𝓝 0) := by
    convert ((h₁.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<2))).div_const 2)
      using 1 <;> (try funext t) <;>
        simp only [Function.comp_apply,id_eq,pow_one,zero_div,neg_mul]
    all_goals ring
  have hp₂ : Tendsto (fun t : ℝ ↦ t^2*Real.exp (-2*t)) atTop (𝓝 0) := by
    convert ((h₂.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<2))).div_const 4)
      using 1 <;> (try funext t) <;>
        simp only [Function.comp_apply,id_eq,zero_div,neg_mul]
    all_goals ring
  refine ⟨?_,?_,?_⟩
  · change Tendsto (fun t : ℝ ↦ 2/5*Real.exp (-t)) atTop (𝓝 0)
    simpa only [mul_zero] using he.const_mul (2/5:ℝ)
  · rw [show washoutC=(fun t : ℝ ↦ 2/5*(Real.exp (-t)+t*Real.exp (-t))) by
      funext t; unfold washoutC; ring]
    simpa only [pow_one,zero_add,mul_zero] using (he.add h₁).const_mul (2/5:ℝ)
  · rw [show washoutEnergy=(fun t : ℝ ↦ 1/5-
        (2*(t^2*Real.exp (-2*t))+6*(t*Real.exp (-2*t))+5*Real.exp (-2*t))/25) by
      funext t; unfold washoutEnergy; ring]
    simpa only [mul_zero,zero_add,zero_div,sub_zero] using
      tendsto_const_nhds.sub
        (((hp₂.const_mul 2).add (hp₁.const_mul 6)).add (he₂.const_mul 5) |>.div_const 25)

def washoutMultiplier (η t : ℝ) : ℝ :=
  Real.exp (η/2*((washoutC t)^2-(2/5:ℝ)^2)-η*washoutEnergy t)

theorem washout_multiplier_limit (η : ℝ) :
    Tendsto (washoutMultiplier η) atTop (𝓝 (Real.exp (-7*η/25))) := by
  have h : Tendsto (fun t ↦ η/2*((washoutC t)^2-(2/5:ℝ)^2)-η*washoutEnergy t)
      atTop (𝓝 (-7*η/25)) := by
    convert (((washout_limits.2.1.pow 2).sub_const ((2/5:ℝ)^2)).const_mul
      (η/2)).sub (washout_limits.2.2.const_mul η) using 1; norm_num; ring
  exact Real.continuous_exp.tendsto _ |>.comp h

theorem trainingC_bounds {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ trainingC t ∧ trainingC t ≤ 2/5 := by
  have he := Real.exp_pos (-t)
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp t) he.le
  have hex : Real.exp t*Real.exp (-t)=1 := by rw [← Real.exp_add]; simp
  rw [hex] at h
  unfold trainingC
  constructor
  · nlinarith
  · nlinarith [mul_nonneg (by linarith : 0 ≤ 1+t) he.le]

def homogeneousMultiplier (η : ℝ) (C : ℝ → ℝ) (s t : ℝ) : ℝ :=
  Real.exp (η/2*(C t^2-C s^2)-η*(∫ r in s..t,C r^2))

/-- The later block has a uniform propagator bound, independent of its
length. In W0 eta is at most two, giving the bound exp(4/25). -/
theorem homogeneous_bound {η s t : ℝ} (hη : 0 ≤ η) (hst : s ≤ t)
    (C : ℝ → ℝ) (ht : |C t| ≤ 2/5) :
    homogeneousMultiplier η C s t ≤ Real.exp (η*2/25) := by
  apply Real.exp_le_exp.mpr
  have hi : 0 ≤ ∫ r in s..t,C r^2 :=
    intervalIntegral.integral_nonneg hst (fun r _ ↦ sq_nonneg _)
  have hs := sq_nonneg (C s)
  have hsq : C t^2 ≤ (2/5:ℝ)^2 := by
    have hh := (sq_le_sq₀ (abs_nonneg (C t)) (by norm_num : (0:ℝ)≤2/5)).2 ht
    simpa only [sq_abs] using hh
  change η/2*(C t^2-C s^2)-η*(∫ r in s..t,C r^2) ≤ _
  nlinarith [mul_nonneg hη hi,mul_le_mul_of_nonneg_left hsq hη,
    mul_nonneg hη hs]

def residualX (x₀ t : ℝ) : ℝ := x₀*Real.exp (-t)
def residualC (x₀ r₀ t : ℝ) : ℝ := (r₀+x₀*t)*Real.exp (-t)
def residualTail (x₀ r₀ t : ℝ) : ℝ :=
  (3*x₀+2*r₀+2*x₀*t)*Real.exp (-t)

theorem residualC_deriv (x₀ r₀ t : ℝ) :
    HasDerivAt (residualC x₀ r₀) (residualX x₀ t-residualC x₀ r₀ t) t := by
  convert ((((hasDerivAt_id t).const_mul x₀).const_add r₀).mul
    ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t))) using 1 <;>
    (try funext s) <;> dsimp [residualC,residualX]
  all_goals ring

theorem residualTail_deriv (x₀ r₀ t : ℝ) :
    HasDerivAt (residualTail x₀ r₀)
      (-(residualX x₀ t+2*residualC x₀ r₀ t)) t := by
  convert (((((hasDerivAt_id t).const_mul (2*x₀)).const_add
    (3*x₀+2*r₀)).mul ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)))) using 1 <;>
    (try funext s) <;> dsimp [residualTail,residualC,residualX]
  all_goals ring

theorem residualTail_limit (x₀ r₀ : ℝ) :
    Tendsto (residualTail x₀ r₀) atTop (𝓝 0) := by
  rw [show residualTail x₀ r₀=(fun t : ℝ ↦
      (3*x₀+2*r₀)*Real.exp (-t)+(2*x₀)*(t*Real.exp (-t))) by
    funext t; unfold residualTail; ring]
  simpa only [mul_zero,zero_add,pow_one] using
    (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (3*x₀+2*r₀)).add
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul (2*x₀))

/-- Presence and its actual trace derivative have a tail integral bound
valid for every later endpoint. This is the L1 estimate used before choosing
the length of the a block. -/
theorem residual_L1 {x₀ r₀ S H : ℝ} (hx : 0 ≤ x₀) (hr : 0 ≤ r₀)
    (hS : 0 ≤ S) (hSH : S ≤ H) :
    (∫ t in S..H, |residualC x₀ r₀ t|+
      |residualX x₀ t-residualC x₀ r₀ t|) ≤ residualTail x₀ r₀ S := by
  have hc : Continuous (residualC x₀ r₀) := by unfold residualC; fun_prop
  have hxc : Continuous (residualX x₀) := by unfold residualX; fun_prop
  have hnon (t : ℝ) (ht : 0 ≤ t) :
      0 ≤ residualX x₀ t ∧ 0 ≤ residualC x₀ r₀ t := by
    unfold residualX residualC
    constructor <;> positivity
  have hb := intervalIntegral.integral_mono_on (μ:=volume) hSH
    ((hc.abs.add (hxc.sub hc).abs).intervalIntegrable _ _)
    ((hxc.add (hc.const_mul 2)).intervalIntegrable _ _) (fun t ht ↦ by
      obtain ⟨hxt,hct⟩ := hnon t (hS.trans ht.1)
      dsimp only [Pi.add_apply,Pi.sub_apply]
      rw [abs_of_nonneg hct]
      have ha := abs_sub (residualX x₀ t) (residualC x₀ r₀ t)
      rw [abs_of_nonneg hxt,abs_of_nonneg hct] at ha
      linarith)
  have hd (t : ℝ) : HasDerivAt (fun t ↦ -residualTail x₀ r₀ t)
      (residualX x₀ t + 2*residualC x₀ r₀ t) t := by
    convert (residualTail_deriv x₀ r₀ t).neg using 1;
      simp only [neg_neg]
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hd t)
    ((hxc.add (hc.const_mul 2)).intervalIntegrable S H)
  dsimp only [Pi.add_apply,Pi.sub_apply] at hb
  rw [hi] at hb
  have htail : 0 ≤ residualTail x₀ r₀ H := by
    unfold residualTail
    have := hS.trans hSH
    positivity
  linarith

end
end MindFormal.ReceiptTiming
