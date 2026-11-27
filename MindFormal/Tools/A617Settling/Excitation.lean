import MindFormal.Tools.ScalarOU
import MindFormal.Tools.BrownianTubeSupport
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic
set_option linter.style.header false

/-! A quantitative control tube for the zero-target reflected OU. The
event depends only on the activity innovation, never on the entering state. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

def risingControl (H c : ℝ) : C(HorizonTime H, ℝ) :=
  ⟨fun t ↦ c * (t : ℝ), by fun_prop⟩

def risingResponse (H c : ℝ) : C(HorizonTime H, ℝ) :=
  ⟨fun t ↦ c * (1 - Real.exp (-(t : ℝ))), by fun_prop⟩

theorem rising_dynamics {H c : ℝ} (hH : 0 ≤ H) (hc : 0 ≤ c) :
    ScalarDynamics hH (risingResponse H c) (risingControl H c)
      (fun s ↦ -(risingResponse H c).IccExtend hH s) := by
  have hi : IntervalIntegrable (fun s ↦ -(risingResponse H c).IccExtend hH s)
      volume 0 H := ((risingResponse H c).IccExtend hH).continuous.neg.intervalIntegrable 0 H
  refine ⟨hi, ⟨ContinuousMap.const _ 0, by simp, fun _ _ _ ↦ le_rfl,
    fun _ _ _ _ ↦ rfl, ?_⟩, ?_⟩
  · intro t
    have hd (s : ℝ) : HasDerivAt
        (fun s ↦ c * (1 - Real.exp (-s)) - c * s)
        (-(c * (1 - Real.exp (-s)))) s := by
      convert (((hasDerivAt_id s).neg.exp.const_sub 1).const_mul c).sub
        ((hasDerivAt_id s).const_mul c) using 1
      · ext u
        rfl
      · change -(c * (1 - Real.exp (-s))) =
          c * -(Real.exp (-s) * (-1)) - c * 1
        ring
    have hci : IntervalIntegrable (fun s : ℝ ↦ -(c * (1 - Real.exp (-s))))
        volume 0 (t : ℝ) := (by fun_prop :
          Continuous (fun s : ℝ ↦ -(c * (1 - Real.exp (-s))))).intervalIntegrable _ _
    have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hd s) hci
    simp only [neg_zero, Real.exp_zero, sub_self, mul_zero, sub_zero] at hf
    have he : (∫ s in (0 : ℝ)..(t : ℝ), -(risingResponse H c).IccExtend hH s) =
        ∫ s in (0 : ℝ)..(t : ℝ), -(c * (1 - Real.exp (-s))) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le t.property.1] at hs
      have hv := Set.IccExtend_val hH (risingResponse H c)
        ⟨s, hs.1, hs.2.trans t.property.2⟩
      change (risingResponse H c).IccExtend hH s = c * (1 - Real.exp (-s)) at hv
      dsimp only
      rw [hv]
    rw [he]
    simp only [risingResponse, risingControl, ContinuousMap.coe_mk,
      ContinuousMap.const_apply, neg_zero, Real.exp_zero, sub_self, mul_zero,
      zero_add, sub_zero, add_zero]
    simpa only [neg_zero, Real.exp_zero, sub_self, mul_zero, sub_zero] using
      (show c * (1 - Real.exp (-(t : ℝ))) =
        (∫ s in (0 : ℝ)..(t : ℝ), -(c * (1 - Real.exp (-s)))) + c * t from by
          linarith [hf])
  · intro t
    exact mul_nonneg hc (sub_nonneg.mpr
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr t.property.1)))

/-- A uniform tube about a rising control gives a uniform lower bound for
the reflected zero-target OU. Reflection is retained. The starting value
may be any nonnegative real, and the path need not be differentiable. -/
theorem rising_tube_lower {H c start δ : ℝ} (hH : 0 ≤ H) (hc : 0 ≤ c)
    (hs : 0 ≤ start) (hδ : 0 ≤ δ) (w : C(HorizonTime H, ℝ))
    (hw : ∀ s, |(w s - w ⟨0, le_rfl, hH⟩) - c * (s : ℝ)| ≤ δ)
    (t : HorizonTime H) :
    c * (1 - Real.exp (-(t : ℝ))) - 2 * δ ≤ scalarOU hH 1 0 start w t := by
  have h := scalar_dissipative_comparison hH (risingResponse H c)
    (scalarOU hH 1 0 start w) (risingControl H c) w _ _
    (rising_dynamics hH hc) (scalarOU_dynamics hH 1 0 hs w) t hδ
    (by rw [scalarOU_initial hH 1 0 hs]; simp only [risingResponse,
      ContinuousMap.coe_mk, neg_zero, Real.exp_zero, sub_self, mul_zero]; linarith)
    (by
      intro s _
      have hh := hw s
      simpa only [risingControl, ContinuousMap.coe_mk, mul_zero, sub_zero, abs_sub_comm]
        using hh)
    (by
      intro s _ horder
      have hl := Set.IccExtend_val hH (risingResponse H c) s
      have hr := Set.IccExtend_val hH (scalarOU hH 1 0 start w) s
      change (risingResponse H c).IccExtend hH s = _ at hl
      change (scalarOU hH 1 0 start w).IccExtend hH s = _ at hr
      rw [hl, hr]
      simpa only [NNReal.coe_one, one_mul, zero_sub] using neg_le_neg horder)
  change c * (1 - Real.exp (-(t : ℝ))) - scalarOU hH 1 0 start w t ≤ 2 * δ at h
  linarith

/-- A quarter-width tube about the control 4t forces the constructed lower
OU above one throughout [1,4]. This supplies an explicit state-independent
excitation event for ST10; the tube probability is proved separately. -/
theorem four_unit_tube_excites (w : C(HorizonTime 4, ℝ))
    (hw : ∀ s, |(w s - w ⟨0, by norm_num, by norm_num⟩) - 4 * (s : ℝ)| ≤ 1 / 4)
    (t : HorizonTime 4) (ht : 1 ≤ (t : ℝ)) :
    1 ≤ scalarOU (by norm_num : (0 : ℝ) ≤ 4) 1 0 0 w t := by
  have h := rising_tube_lower (by norm_num : (0 : ℝ) ≤ 4)
    (by norm_num : (0 : ℝ) ≤ 4) (by norm_num : (0 : ℝ) ≤ 0)
    (by norm_num : (0 : ℝ) ≤ 1 / 4) w hw t
  have he : Real.exp (-(t : ℝ)) ≤ (1 / 2 : ℝ) := by
    calc
      Real.exp (-(t : ℝ)) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (neg_le_neg ht)
      _ ≤ 1 / 2 := by
        rw [Real.exp_neg]
        simpa only [one_div] using
          one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) Real.exp_one_gt_two.le
  linarith

/-- The actual Brownian innovation has a strictly positive probability of
lying in that control tube, for every positive amplitude. No excitation
probability, independence from endogenous coefficients or support property
is supplied as a hypothesis. -/
theorem four_unit_tube_probability {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B μ)
    {ε : ℝ} (hε : 0 < ε) :
    0 < μ {ω | ∀ t ≤ (4 : ℝ≥0), |ε * B t ω - 4 * (t : ℝ)| < 1 / 4} := by
  have h := BrownianTube.brownian_translatedTube hB (fun t ↦ 4 / ε * (t : ℝ))
    (by fun_prop) (by simp) (4 : ℝ≥0)
    (show (0 : ℝ) < 1 / (4 * ε) by positivity)
  apply h.trans_le (measure_mono ?_)
  intro ω hω t ht
  calc
    |ε * B t ω - 4 * (t : ℝ)| = |ε * (B t ω - 4 / ε * (t : ℝ))| := by
      congr 1
      field_simp
    _ = ε * |B t ω - 4 / ε * (t : ℝ)| := by rw [abs_mul, abs_of_pos hε]
    _ < ε * (1 / (4 * ε)) := mul_lt_mul_of_pos_left (hω t ht) hε
    _ = 1 / 4 := by field_simp

end
end MindFormal.A617Settling
