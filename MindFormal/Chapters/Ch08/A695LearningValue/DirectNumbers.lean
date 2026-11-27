import MindFormal.Chapters.Ch08.A695LearningValue.DirectEstimate
import MindFormal.Chapters.Ch08.ValueCurves
import Mathlib.Analysis.Complex.ExponentialBounds

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695LearningValue.Direct
noncomputable section
open Set MeasureTheory

theorem exp_17_40 : (1 / 2 : ℝ) < Real.exp (-(17 / 40)) := by
  have he := Real.exp_bound_div_one_sub_of_interval' (by norm_num : (0 : ℝ) < 17 / 40)
    (by norm_num : (17 / 40 : ℝ) < 1)
  rw [Real.exp_neg]
  rw [← one_div (Real.exp _)]
  apply (lt_div_iff₀ (Real.exp_pos _)).mpr
  norm_num at he
  linarith

theorem exp_3_10 : (1 / 2 : ℝ) < Real.exp (-(3 / 10)) := by
  have he := Real.exp_bound_div_one_sub_of_interval' (by norm_num : (0 : ℝ) < 3 / 10)
    (by norm_num : (3 / 10 : ℝ) < 1)
  rw [Real.exp_neg]
  rw [← one_div (Real.exp _)]
  apply (lt_div_iff₀ (Real.exp_pos _)).mpr
  norm_num at he
  linarith

theorem exp_neg_two : (1 / 9 : ℝ) < Real.exp (-2) := by
  have he := Real.exp_one_lt_three
  have hp := Real.exp_pos (1 : ℝ)
  have htwo : Real.exp (2 : ℝ) < 9 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  rw [Real.exp_neg]
  rw [← one_div (Real.exp _)]
  apply (lt_div_iff₀ (Real.exp_pos _)).mpr
  linarith

theorem exp_neg_3_5 : (2 / 5 : ℝ) ≤ Real.exp (-(3 / 5)) := by
  have he := Real.exp_bound_div_one_sub_of_interval (by norm_num : (0 : ℝ) ≤ 3 / 5)
    (by norm_num : (3 / 5 : ℝ) < 1)
  rw [Real.exp_neg]
  rw [← one_div (Real.exp _)]
  apply (le_div_iff₀ (Real.exp_pos _)).mpr
  norm_num at he
  linarith

/-- Uniform kernel and logarithmic derivative bounds over both finite
delivery windows and every intermediate delay. -/
theorem delay_kernel_bounds {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (3 / 10)) :
    (1 / 2 : ℝ) < delayKernel 1 (1 / 8) s ∧
    delayKernel 1 (1 / 8) s * (2 * (1 / 8) * Real.exp (-2 * s) - 1) ≤ -(3 / 8) ∧
    (1 / 18 : ℝ) < delayKernel 1 2 s ∧
    (1 / 30 : ℝ) ≤ delayKernel 1 2 s * (4 * Real.exp (-2 * s) - 1) := by
  have he0 : 0 < Real.exp (-2 * s) := Real.exp_pos _
  have he1 : Real.exp (-2 * s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hs.1])
  have he3 : (2 / 5 : ℝ) ≤ Real.exp (-2 * s) :=
    exp_neg_3_5.trans (Real.exp_le_exp.mpr (by linarith [hs.2]))
  have hkp : (1 / 2 : ℝ) < delayKernel 1 (1 / 8) s := by
    apply exp_17_40.trans_le
    apply Real.exp_le_exp.mpr
    linarith [hs.2]
  have hkm : (1 / 18 : ℝ) < delayKernel 1 2 s := by
    have hh : (1 / 18 : ℝ) < Real.exp (-(3 / 10)) * Real.exp (-2) := by
      nlinarith [exp_3_10, exp_neg_two, Real.exp_pos (-(3 / 10)), Real.exp_pos (-2)]
    apply hh.trans_le
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith [hs.2]
  refine ⟨hkp, ?_, hkm, ?_⟩
  · have hneg : 2 * (1 / 8 : ℝ) * Real.exp (-2 * s) - 1 ≤ -(3 / 4) := by linarith
    have hh := mul_le_mul_of_nonneg_left hneg (le_trans (by norm_num) hkp.le)
    nlinarith
  · have hpos : (3 / 5 : ℝ) ≤ 4 * Real.exp (-2 * s) - 1 := by linarith
    have hh := mul_le_mul hkm.le hpos (by norm_num : (0 : ℝ) ≤ 3 / 5)
      (le_trans (by norm_num) hkm.le)
    norm_num at hh
    simpa only [neg_mul] using hh

def delayValue (eta chi d : ℝ) : ℝ :=
  eta * Real.exp (chi * Real.exp (-2)) *
    ∫ s in d..d + 1 / 4, delayKernel 1 chi s

/-- The two evaluated finite reference changes. Both margins exceed
10^-4, with the signs reversed on the two elements. -/
theorem delay_reference_margins :
    (∀ d ∈ Icc (0 : ℝ) (1 / 20), (1 / 256 : ℝ) ≤ delayValue (1 / 32) (1 / 8) d ∧
      (1 / 144 : ℝ) < delayValue (1 / 2) 2 d) ∧
    delayValue (1 / 32) (1 / 8) (1 / 20) - delayValue (1 / 32) (1 / 8) 0 ≤ -(3 / 20480) ∧
    (1 / 4800 : ℝ) < delayValue (1 / 2) 2 (1 / 20) - delayValue (1 / 2) 2 0 := by
  have hc (chi : ℝ) : Continuous (delayKernel 1 chi) := by unfold delayKernel; fun_prop
  have hp : 1 ≤ Real.exp ((1 / 8 : ℝ) * Real.exp (-2)) :=
    Real.one_le_exp (by positivity)
  have hm : 1 < Real.exp ((2 : ℝ) * Real.exp (-2)) :=
    Real.one_lt_exp_iff.mpr (by positivity)
  have hlow (d : ℝ) (hd : d ∈ Icc (0 : ℝ) (1 / 20)) :
      (1 / 8 : ℝ) ≤ ∫ s in d..d + 1 / 4, delayKernel 1 (1 / 8) s ∧
      (1 / 72 : ℝ) ≤ ∫ s in d..d + 1 / 4, delayKernel 1 2 s := by
    constructor
    · have hh := intervalIntegral.integral_mono_on (by linarith : d ≤ d + (1 / 4 : ℝ))
        (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ (1 / 2 : ℝ)) volume d (d + 1 / 4))
        ((hc (1 / 8)).intervalIntegrable _ _) (fun s hs ↦
          (delay_kernel_bounds ⟨by linarith [hd.1, hs.1], by linarith [hd.2, hs.2]⟩).1.le)
      norm_num at hh
      linarith
    · have hh := intervalIntegral.integral_mono_on (by linarith : d ≤ d + (1 / 4 : ℝ))
        (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ (1 / 18 : ℝ)) volume d (d + 1 / 4))
        ((hc 2).intervalIntegrable _ _) (fun s hs ↦
          (delay_kernel_bounds ⟨by linarith [hd.1, hs.1], by linarith [hd.2, hs.2]⟩).2.2.1.le)
      norm_num at hh
      linarith
  have hdiffP {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) (3 / 10))
      (hy : y ∈ Icc (0 : ℝ) (3 / 10)) (hxy : x ≤ y) :
      delayKernel 1 (1 / 8) y - delayKernel 1 (1 / 8) x ≤ -(3 / 8 : ℝ) * (y - x) := by
    apply (convex_Icc (0 : ℝ) (3 / 10)).image_sub_le_mul_sub_of_deriv_le
      (hc _).continuousOn (fun z _ ↦ (delayKernel_hasDerivAt 1 (1 / 8) z).differentiableAt.differentiableWithinAt)
      (fun z hz ↦ ?_) x hx y hy hxy
    rw [(delayKernel_hasDerivAt 1 (1 / 8) z).deriv]
    simpa only [one_mul, mul_one] using (delay_kernel_bounds (interior_subset hz)).2.1
  have hdiffM {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) (3 / 10))
      (hy : y ∈ Icc (0 : ℝ) (3 / 10)) (hxy : x ≤ y) :
      (1 / 30 : ℝ) * (y - x) ≤ delayKernel 1 2 y - delayKernel 1 2 x := by
    apply (convex_Icc (0 : ℝ) (3 / 10)).mul_sub_le_image_sub_of_le_deriv
      (hc _).continuousOn (fun z _ ↦ (delayKernel_hasDerivAt 1 2 z).differentiableAt.differentiableWithinAt)
      (fun z hz ↦ ?_) x hx y hy hxy
    rw [(delayKernel_hasDerivAt 1 2 z).deriv]
    simpa only [one_mul, mul_one, show (2 : ℝ) * 2 = 4 by norm_num]
      using (delay_kernel_bounds (interior_subset hz)).2.2.2
  have hJP := (convex_Icc (0 : ℝ) (1 / 20)).image_sub_le_mul_sub_of_deriv_le
    (f := fun d ↦ ∫ s in d..d + 1 / 4, delayKernel 1 (1 / 8) s)
    (fun d _ ↦ (delay_integral_hasDerivAt 1 (1 / 8) (1 / 4) d).continuousAt.continuousWithinAt)
    (fun d _ ↦ (delay_integral_hasDerivAt 1 (1 / 8) (1 / 4) d).differentiableAt.differentiableWithinAt)
    (C := -(3 / 32 : ℝ)) (by
      intro d hd
      have hdi : d ∈ Icc (0 : ℝ) (1 / 20) := interior_subset hd
      rw [(delay_integral_hasDerivAt 1 (1 / 8) (1 / 4) d).deriv]
      have hh := hdiffP ⟨hdi.1, by linarith [hdi.2]⟩
        (y := d + 1 / 4) ⟨by linarith [hdi.1], by linarith [hdi.2]⟩ (by linarith)
      linarith) 0 (by norm_num) (1 / 20) (by norm_num) (by norm_num)
  have hJM := (convex_Icc (0 : ℝ) (1 / 20)).mul_sub_le_image_sub_of_le_deriv
    (f := fun d ↦ ∫ s in d..d + 1 / 4, delayKernel 1 2 s)
    (fun d _ ↦ (delay_integral_hasDerivAt 1 2 (1 / 4) d).continuousAt.continuousWithinAt)
    (fun d _ ↦ (delay_integral_hasDerivAt 1 2 (1 / 4) d).differentiableAt.differentiableWithinAt)
    (C := (1 / 120 : ℝ)) (by
      intro d hd
      have hdi : d ∈ Icc (0 : ℝ) (1 / 20) := interior_subset hd
      rw [(delay_integral_hasDerivAt 1 2 (1 / 4) d).deriv]
      have hh := hdiffM ⟨hdi.1, by linarith [hdi.2]⟩
        (y := d + 1 / 4) ⟨by linarith [hdi.1], by linarith [hdi.2]⟩ (by linarith)
      linarith) 0 (by norm_num) (1 / 20) (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · intro d hd
    have hl := hlow d hd
    unfold delayValue
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr hp) (by linarith [hl.1] : 0 ≤ ∫ s in d..d + 1 / 4, delayKernel 1 (1 / 8) s)]
    · have hh := mul_lt_mul_of_pos_right hm (by linarith [hl.2] : 0 < ∫ s in d..d + 1 / 4, delayKernel 1 2 s)
      nlinarith
  · unfold delayValue
    have hh := mul_le_mul_of_nonneg_left hJP (by positivity : 0 ≤ (1 / 32 : ℝ) * Real.exp ((1 / 8 : ℝ) * Real.exp (-2)))
    nlinarith
  · unfold delayValue
    have hh := mul_lt_mul_of_pos_right hm (by linarith [hJM] : 0 <
      (∫ s in (1 / 20 : ℝ)..1 / 20 + 1 / 4, delayKernel 1 2 s) - ∫ s in (0 : ℝ)..0 + 1 / 4, delayKernel 1 2 s)
    nlinarith

theorem exp_budget : Real.exp (4 + 1 / 100000000 : ℝ) < 55 := by
  have hb : Real.exp (1 : ℝ) ≤ 27183 / 10000 :=
    Real.exp_one_lt_d9.le.trans (by norm_num)
  have hfour : Real.exp (4 : ℝ) ≤ (27183 / 10000 : ℝ) ^ 4 := by
    have hh := pow_le_pow_left₀ (Real.exp_pos (1 : ℝ)).le hb 4
    simpa only [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] using hh
  have hs := Real.exp_bound_div_one_sub_of_interval (by norm_num : (0 : ℝ) ≤ 1 / 100000000)
    (by norm_num : (1 / 100000000 : ℝ) < 1)
  rw [Real.exp_add]
  calc
    _ ≤ (27183 / 10000 : ℝ) ^ 4 * (1 / (1 - 1 / 100000000 : ℝ)) :=
      mul_le_mul hfour hs (Real.exp_pos _).le (by positivity)
    _ < 55 := by norm_num

/-- The numerical activity radius with strictly positive activity rate. -/
theorem activity_budget {nu : ℝ} (hnu : 0 < nu) (hnuMax : nu ≤ 1 / 10000000000) :
    0 ≤ activityRadius nu (1 / 10) 1 (1 / 100000000000) ∧
    activityRadius nu (1 / 10) 1 (1 / 100000000000) < 2001 / 10000000000000 := by
  have he := Real.exp_bound_div_one_sub_of_interval (by norm_num : (0 : ℝ) ≤ 2 / 10000000000)
    (by norm_num : (2 / 10000000000 : ℝ) < 1)
  have hmono : Real.exp (2 * nu * 1) ≤ 1 / (1 - 2 / 10000000000 : ℝ) :=
    (Real.exp_le_exp.mpr (by linarith)).trans he
  constructor
  · unfold activityRadius
    positivity
  · unfold activityRadius
    calc
      _ ≤ 2 * ((1 / 10000000000 : ℝ) * (1 - 1 / 10) * 1 + 1 / 100000000000) *
          (1 / (1 - 2 / 10000000000 : ℝ)) :=
        mul_le_mul (by linarith) hmono (Real.exp_pos _).le (by norm_num)
      _ < 2001 / 10000000000000 := by norm_num

/-- The joint value error is below 1.1e-7 for both printed positive rates. -/
theorem value_budget {nu eta : ℝ} (hnu : 0 < nu) (hnuMax : nu ≤ 1 / 10000000000)
    (heta : 0 ≤ eta) (hetaMax : eta ≤ 1 / 2) :
    2 * valueError eta 1 1 1 (activityRadius nu (1 / 10) 1 (1 / 100000000000))
      1 1 (1 / 100000000000) 4 < 11 / 100000000 := by
  let X := activityRadius nu (1 / 10) 1 (1 / 100000000000)
  have hX : 0 ≤ X ∧ X ≤ 2001 / 10000000000000 :=
    ⟨(activity_budget hnu hnuMax).1, (activity_budget hnu hnuMax).2.le⟩
  have hP : (1 + X) ^ 2 ≤ (1 + (2001 / 10000000000000 : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hL : valueLinear eta 1 1 (1 + X) 4 ≤ 4 + 1 / 100000000 := by
    have hh := mul_le_mul hetaMax hP (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    norm_num [valueLinear] at hh ⊢
    nlinarith
  have hX0 := hX.1
  have hD : valueDefect eta 1 1 1 X 1 1 4 ≤
      (1 / 2 : ℝ) * (2001 / 10000000000000) *
        (1 + 8 * (2 + 2001 / 10000000000000) * (1 / 2)) := by
    calc
      valueDefect eta 1 1 1 X 1 1 4 = eta * X * (1 + 8 * (2 + X) * eta) := by
        simp only [valueDefect, inv_one, Nat.cast_ofNat, mul_one]
        ring
      _ ≤ (1 / 2 : ℝ) * (2001 / 10000000000000) *
          (1 + 8 * (2 + 2001 / 10000000000000) * (1 / 2)) := by
        gcongr <;> first | positivity | linarith [hX.2]
  have hD0 : 0 ≤ valueDefect eta 1 1 1 X 1 1 4 := by
    unfold valueDefect
    positivity
  have he : Real.exp (valueLinear eta 1 1 (1 + X) 4 * 1) < 55 :=
    (Real.exp_le_exp.mpr (by simpa only [mul_one] using hL)).trans_lt exp_budget
  change 2 * ((1 / 100000000000 + valueDefect eta 1 1 1 X 1 1 4) *
    Real.exp (valueLinear eta 1 1 (1 + X) 4 * 1)) < _
  have hb := mul_lt_mul_of_pos_left he (by linarith : 0 < (1 / 100000000000 : ℝ) + valueDefect eta 1 1 1 X 1 1 4)
  norm_num at hD
  nlinarith

end
end MindFormal.A695LearningValue.Direct
