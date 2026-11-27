import MindFormal.Tools.A699Shared.GaussianMills
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory Filter
open scoped Topology

theorem exponential_second_moment {k : ℝ} (hk : 0 < k) :
    IntegrableOn (fun v : ℝ ↦ v ^ 2 * Real.exp (-k * v)) (Ioi 0) ∧
      (∫ v in Ioi (0 : ℝ), v ^ 2 * Real.exp (-k * v)) = 2 / k ^ 3 := by
  constructor
  · have h := integrableOn_rpow_mul_exp_neg_mul_rpow
      (s := (2 : ℕ)) (p := 1) (b := k) (by norm_num) (by norm_num) hk
    simpa only [Real.rpow_natCast, Real.rpow_one] using h
  · have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 3) (by norm_num) hk
    have hΓ : Real.Gamma 3 = 2 := by norm_num
    norm_num only [show (3 : ℝ) - 1 = (2 : ℕ) by norm_num, Real.rpow_natCast, hΓ] at h
    convert h using 1
    · congr 1
      funext v
      simp only [neg_mul, Real.rpow_two]
    · rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
      ring

/-- Explicit Mills upper bound and integrable error. Both follow from
`1 - exp(-z) ≤ z` under the exact translated Gaussian integral, including
the computed second exponential moment. -/
theorem gaussianMills_error {ν u : ℝ} (hν : 0 < ν) (hu : 0 < u) :
    0 ≤ 1 / (2 * ν * u) - gaussianMills ν u ∧
      1 / (2 * ν * u) - gaussianMills ν u ≤ 1 / (4 * ν ^ 2 * u ^ 3) := by
  let k := 2 * ν * u
  have hk : 0 < k := by dsimp only [k]; positivity
  let g := fun v : ℝ ↦ Real.exp (-k * v)
  let f := fun v : ℝ ↦ Real.exp (-2 * ν * u * v - ν * v ^ 2)
  have hg : IntegrableOn g (Ioi 0) := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hk) 0
  have hf : IntegrableOn f (Ioi 0) := gaussianMills_integrand_integrable hν hu.le
  have hmoment := exponential_second_moment hk
  have hge : (∫ v in Ioi (0 : ℝ), g v) = 1 / k := by
    change (∫ v in Ioi (0 : ℝ), Real.exp (-k * v)) = 1 / k
    rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hk)]
    simp only [mul_zero, Real.exp_zero, div_neg, neg_div, neg_neg]
  have hfe : (∫ v in Ioi (0 : ℝ), f v) = gaussianMills ν u :=
    (gaussianMills_integral hν hu.le).symm
  have hfg (v : ℝ) : f v = g v * Real.exp (-ν * v ^ 2) := by
    dsimp only [f, g]
    rw [← Real.exp_add]
    congr 1
    dsimp only [k]
    ring
  have hle : (∫ v in Ioi (0 : ℝ), f v) ≤ ∫ v in Ioi (0 : ℝ), g v := by
    apply integral_mono hf hg
    intro v
    rw [hfg v]
    exact mul_le_of_le_one_right (Real.exp_pos _).le
      (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg v]))
  have herror : (∫ v in Ioi (0 : ℝ), g v) - (∫ v in Ioi (0 : ℝ), f v) ≤
      ν * (2 / k ^ 3) := by
    rw [← integral_sub hg hf, ← hmoment.2, ← integral_const_mul]
    apply integral_mono (hg.sub hf) (hmoment.1.const_mul ν)
    intro v
    change g v - f v ≤ ν * (v ^ 2 * Real.exp (-k * v))
    rw [hfg v]
    have he := Real.add_one_le_exp (-ν * v ^ 2)
    have hh := mul_le_mul_of_nonneg_left he (Real.exp_pos (-k * v)).le
    dsimp only [g]
    nlinarith
  rw [hge, hfe] at hle herror
  refine ⟨sub_nonneg.mpr hle, ?_⟩
  convert herror using 1
  dsimp only [k]
  field_simp
  ring

end
end MindFormal.A699Shared
