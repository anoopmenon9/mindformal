import MindFormal.Tools.ReflectedOU.HalfNormal
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.ReflectedOU
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

theorem gaussian_first_half_integral :
    ∫ x : ℝ in Ioi 0, x*Real.exp (-x^2) = (1/2 : ℝ) := by
  have h := integral_mul_cexp_neg_mul_sq (b := (1 : ℂ)) (by norm_num)
  have he : (fun x : ℝ ↦ (x : ℂ)*Complex.exp (-(1 : ℂ)*(x : ℂ)^2)) =
      fun x : ℝ ↦ ((x*Real.exp (-x^2) : ℝ) : ℂ) := by
    funext x
    simp only [Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_neg,
      Complex.ofReal_pow,neg_one_mul]
  rw [he] at h
  have hh := (integral_ofReal (𝕜 := ℂ) (μ := volume.restrict (Ioi (0 : ℝ)))
    (f := fun x : ℝ ↦ x*Real.exp (-x^2))).symm.trans h
  have hr := congrArg Complex.re hh
  norm_num at hr
  exact hr

theorem gaussian_half_abs_mean :
    ∫ x : ℝ, |x| ∂gaussianReal 0 (1/2) = (Real.sqrt Real.pi)⁻¹ := by
  have hi : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 (1/2)) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  rw [integral_abs_eq_two_mul_integral_posPart_sub_integral hi,integral_id_gaussianReal,
    sub_zero,integral_gaussianReal_eq_integral_smul (by norm_num : (1/2 : ℝ≥0) ≠ 0)]
  have hf : (fun x : ℝ ↦ gaussianPDFReal 0 (1/2) x • x⁺) =
      fun x ↦ (Real.sqrt Real.pi)⁻¹ *
        (Ioi (0 : ℝ)).indicator (fun y ↦ y*Real.exp (-y^2)) x := by
    funext x
    have hvar : ((1/2 : ℝ≥0) : ℝ) = 1/2 := by norm_num
    simp only [gaussianPDFReal,hvar,sub_zero,smul_eq_mul]
    rw [show (2*Real.pi*(1/2:ℝ)) = Real.pi by ring]
    by_cases hx : 0 < x
    · rw [Set.indicator_of_mem (show x ∈ Ioi (0:ℝ) from hx)]
      simp only [posPart_eq_self.mpr hx.le]
      norm_num
      ring
    · rw [Set.indicator_of_notMem (show x ∉ Ioi (0:ℝ) from hx)]
      simp only [posPart_eq_zero.mpr (le_of_not_gt hx),mul_zero]
  rw [hf,integral_const_mul,integral_indicator measurableSet_Ioi,gaussian_first_half_integral]
  ring

theorem halfNormal_scale {a : ℝ} (ha : 0 ≤ a) :
    (gaussianReal 0 (1/2)).map (fun x ↦ Real.sqrt 2*a*|x|) = halfNormal a := by
  let c := Real.sqrt 2*a
  have hc : 0 ≤ c := mul_nonneg (Real.sqrt_nonneg _) ha
  have he : (fun x : ℝ ↦ c*|x|) = abs ∘ (fun x ↦ c*x) := by
    funext x
    simp only [Function.comp_apply,abs_mul,abs_of_nonneg hc]
  rw [show (fun x : ℝ ↦ Real.sqrt 2*a*|x|) = (fun x : ℝ ↦ c*|x|) from rfl,he,
    ← Measure.map_map measurable_abs (by fun_prop),gaussianReal_map_const_mul,mul_zero]
  unfold halfNormal
  congr 2
  apply NNReal.coe_injective
  rw [Real.coe_toNNReal _ (sq_nonneg a)]
  simp only [NNReal.coe_mul,NNReal.coe_mk,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
  dsimp [c]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem halfNormal_integrable {a : ℝ} (ha : 0 ≤ a) : Integrable id (halfNormal a) := by
  rw [← halfNormal_scale ha]
  apply (integrable_map_measure aestronglyMeasurable_id (by fun_prop)).mpr
  exact ((memLp_id_gaussianReal 1).integrable le_rfl).abs.const_mul _

theorem halfNormal_mean {a : ℝ} (ha : 0 ≤ a) :
    ∫ x : ℝ, x ∂halfNormal a = a*Real.sqrt (2/Real.pi) := by
  rw [← halfNormal_scale ha,
    integral_map (by fun_prop) (f := fun x : ℝ ↦ x) (by fun_prop)]
  rw [integral_const_mul,gaussian_half_abs_mean,Real.sqrt_div (by norm_num)]
  ring

end
end MindFormal.ReflectedOU
