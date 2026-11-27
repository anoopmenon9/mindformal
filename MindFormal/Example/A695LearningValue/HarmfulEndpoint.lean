import MindFormal.Example.A695LearningValue.HarmfulConvolution
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Harmful
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

theorem deficit_linear_bound (ρ : SmallPause) {t : ℝ}
    (ht : (ρ : ℝ) ≤ t) (ht2 : t ≤ 2 * (ρ : ℝ)) :
    |deficitLinear ρ t| ≤ (ρ : ℝ) := by
  rw [abs_le]
  dsimp [deficitLinear]
  constructor <;> linarith [ρ.property.1]

theorem weighted_target_error (eps : ℝ) (ρ : SmallPause) {t : ℝ}
    (ht : (ρ : ℝ) ≤ t) (ht2 : t < 2 * (ρ : ℝ)) :
    |Real.exp (-(3*(ρ : ℝ)-t)) * (target eps ρ 1 t-3/20) - deficitLinear ρ t| ≤
      20 * (ρ : ℝ) ^ 2 := by
  let E := Real.exp (-(3*(ρ : ℝ)-t))
  have he0 : 0 ≤ E := (Real.exp_pos _).le
  have he1 : E ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ρ.property.1])
  have heabs : |E| ≤ 1 := by rw [abs_of_nonneg he0]; exact he1
  have harg : |-(3*(ρ : ℝ)-t)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [ρ.property.1,ρ.property.2]
  have heerr : |E-1| ≤ 4 * (ρ : ℝ) := by
    have hh := Real.abs_exp_sub_one_le (x := -(3*(ρ : ℝ)-t)) harg
    dsimp [E]
    rw [abs_of_nonpos (by linarith [ρ.property.1] : -(3*(ρ : ℝ)-t) ≤ 0)] at hh
    linarith
  have herr := second_target_error eps ρ ht ht2
  have hL := deficit_linear_bound ρ ht ht2.le
  have h1 : |E * (target eps ρ 1 t-3/20-deficitLinear ρ t)| ≤ 10 * (ρ : ℝ)^2 := by
    rw [abs_mul]
    nlinarith [mul_le_mul heabs herr (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)]
  have h2 : |(E-1) * deficitLinear ρ t| ≤ 4 * (ρ : ℝ)^2 := by
    rw [abs_mul]
    nlinarith [mul_le_mul heerr hL (abs_nonneg _)
      (by have hh := ρ.property.1; positivity : 0 ≤ 4*(ρ : ℝ))]
  have he : E * (target eps ρ 1 t-3/20)-deficitLinear ρ t =
      E * (target eps ρ 1 t-3/20-deficitLinear ρ t)+(E-1)*deficitLinear ρ t := by ring
  change |E * (target eps ρ 1 t-3/20)-deficitLinear ρ t| ≤ _
  rw [he]
  nlinarith [abs_add_le (E * (target eps ρ 1 t-3/20-deficitLinear ρ t))
    ((E-1)*deficitLinear ρ t),sq_nonneg (ρ : ℝ)]

theorem deficit_linear_integral (ρ : SmallPause) :
    (∫ t in (ρ : ℝ)..(2*(ρ : ℝ)),deficitLinear ρ t) = -chi * (ρ : ℝ)^2 := by
  unfold deficitLinear
  rw [intervalIntegral.integral_sub
    ((show Continuous (fun t : ℝ ↦ -(13637/2000000 : ℝ)*t) by fun_prop).intervalIntegrable _ _)
    intervalIntegrable_const,
    intervalIntegral.integral_const_mul,integral_id,intervalIntegral.integral_const]
  norm_num only [smul_eq_mul]
  unfold chi
  ring

/-- The full learner has the source's harmful second-order coefficient,
with a uniform, evaluated cubic remainder. -/
theorem second_endpoint_error (eps : ℝ) (ρ : SmallPause) :
    |x eps ρ 1 (3*(ρ : ℝ))-(trough ρ-chi*(ρ : ℝ)^2)| ≤ 20*(ρ : ℝ)^3 := by
  have hab : (ρ : ℝ) ≤ 2*(ρ : ℝ) := by linarith [ρ.property.1]
  have htgt := target_integrable eps ρ 1 ρ.property.1.le hab
  have hf : IntervalIntegrable
      (fun t : ℝ ↦ Real.exp (-(3*(ρ : ℝ)-t)) * (target eps ρ 1 t-3/20) - deficitLinear ρ t)
      volume (ρ : ℝ) (2*(ρ : ℝ)) :=
    ((htgt.sub intervalIntegrable_const).continuousOn_mul (by fun_prop)).sub
      ((show Continuous (deficitLinear ρ) by unfold deficitLinear; fun_prop).intervalIntegrable _ _)
  have hh := constant_integral_error_Ioo hab hf (c := 0) (E := 20*(ρ : ℝ)^2) (by
    intro t ht
    simpa only [sub_zero] using weighted_target_error eps ρ ht.1.le ht.2)
  have hk : IntervalIntegrable
      (fun t : ℝ ↦ Real.exp (-(3*(ρ : ℝ)-t)) * (target eps ρ 1 t-3/20))
      volume (ρ : ℝ) (2*(ρ : ℝ)) :=
    (htgt.sub intervalIntegrable_const).continuousOn_mul (by fun_prop)
  rw [intervalIntegral.integral_sub hk
    ((show Continuous (deficitLinear ρ) by unfold deficitLinear; fun_prop).intervalIntegrable _ _),
    deficit_linear_integral,← second_endpoint_identity] at hh
  simp only [mul_zero,sub_zero] at hh
  have he : x eps ρ 1 (3*(ρ : ℝ))-(trough ρ-chi*(ρ : ℝ)^2) =
      x eps ρ 1 (3*(ρ : ℝ))-trough ρ- -chi*(ρ : ℝ)^2 := by ring
  rw [he]
  nlinarith [hh]

def need (ρ : SmallPause) : ℝ := trough ρ-chi*(ρ : ℝ)^2/4

theorem second_endpoint_lost (eps : ℝ) (ρ : SmallPause) (hρ : (ρ : ℝ) ≤ 1 / 100000) :
    x eps ρ 1 (3*(ρ : ℝ)) < need ρ := by
  have hh := (abs_le.mp (second_endpoint_error eps ρ)).2
  have hq : 0 < (ρ : ℝ)^2 := sq_pos_of_pos ρ.property.1
  have hc : 20*(ρ : ℝ)^3 < (3/4)*chi*(ρ : ℝ)^2 := by
    have hmul := mul_le_mul_of_nonneg_right hρ hq.le
    unfold chi
    nlinarith
  unfold need
  linarith

end
end MindFormal.A695LearningValue.Harmful
