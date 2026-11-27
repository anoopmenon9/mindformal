import MindFormal.Tools.A630GameLearning.Comparison

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A630GameLearning.Comparison
noncomputable section
open Set MeasureTheory

theorem dose_derivative (z t : ℝ) :
    HasDerivAt (dose z) (integrand z t) t := by
  have h₁ := ((hasDerivAt_id t).const_mul (-squareSum z)).exp
  have h₂ := ((hasDerivAt_id t).const_mul (-2*squareSum z)).exp
  have h := ((((hasDerivAt_const t 1).sub h₁).const_mul (1-presence z 0/20)).sub
    (((hasDerivAt_const t 1).sub h₂).const_mul (1/8))).div_const (squareSum z)
  convert h using 1
  · rfl
  · dsimp only [integrand, id_eq, presence, Matrix.cons_val_zero]
    field_simp [(squareSum_pos z).ne']
    ring

theorem dose_integral (z t : ℝ) : (∫ s in (0 : ℝ)..t, integrand z s) = dose z t := by
  have hc : Continuous (integrand z) := by unfold integrand; fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ dose_derivative z s) (hc.intervalIntegrable 0 t)
  simpa only [dose, mul_zero, Real.exp_zero, sub_self, mul_zero, zero_sub, zero_div, sub_zero]
    using h

theorem squareSum_bounds {z : ℝ} (hz : z ∈ Icc (0 : ℝ) (1/10)) :
    1/10 ≤ squareSum z ∧ squareSum z ≤ 12/100 := by
  dsimp [squareSum]
  constructor
  · nlinarith [sq_nonneg z]
  · nlinarith [hz.1, hz.2]

theorem integrand_lower {z t : ℝ} (hz : z ∈ Icc (0 : ℝ) (1/10))
    (ht : t ∈ Icc (0 : ℝ) 1) : 3/5 < integrand z t := by
  have hS := squareSum_bounds hz
  have he : 886/1000 < Real.exp (-squareSum z*t) := by
    have h := exp_bounds.2.1
    exact lt_of_lt_of_le (by linarith : 886/1000 < Real.exp (-(12/100 : ℝ)))
      (Real.exp_le_exp.mpr (by nlinarith [mul_le_mul hS.2 ht.2 ht.1 (by norm_num : (0:ℝ) ≤ 12/100)]))
  have he₂ : Real.exp (-2*squareSum z*t) ≤ 1 := Real.exp_le_one_iff.mpr (by
    have := squareSum_pos z
    nlinarith [mul_nonneg (squareSum_pos z).le ht.1])
  have hp := mul_nonneg hz.1 (Real.exp_pos (-squareSum z*t)).le
  dsimp [integrand]
  nlinarith

theorem dose_lower {z : ℝ} (hz : z ∈ Icc (0 : ℝ) (1/10)) : 3/5 < dose z 1 := by
  rw [← dose_integral]
  have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by norm_num : (0:ℝ) < 1) (f := fun _ ↦ (3/5:ℝ))
    continuousOn_const (by unfold integrand; fun_prop)
    (fun t ht ↦ (integrand_lower hz ⟨ht.1.le,ht.2⟩).le)
    ⟨0, by norm_num, integrand_lower hz (by norm_num)⟩
  simpa using h

theorem integrand_lower_signed {z t : ℝ} (hz : z∈Icc (-(1/10):ℝ) (1/10))
    (ht : t∈Icc (0:ℝ) 1) : 3/5 < integrand z t := by
  have hS : 0<squareSum z ∧ squareSum z≤12/100 := by
    refine ⟨squareSum_pos z,?_⟩
    dsimp [squareSum]
    nlinarith [hz.1,hz.2]
  have he : 886/1000<Real.exp (-squareSum z*t) := by
    exact lt_of_lt_of_le (by linarith [exp_bounds.2.1] :
      886/1000<Real.exp (-(12/100:ℝ)))
      (Real.exp_le_exp.mpr (by
        nlinarith [mul_le_mul hS.2 ht.2 ht.1 (by norm_num : (0:ℝ)≤12/100)]))
  have he₂ : Real.exp (-2*squareSum z*t)≤1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hS.1.le ht.1])
  have hA : 985/1000≤99/100+z/20 := by linarith [hz.1]
  have hp := mul_le_mul_of_nonneg_right hA (Real.exp_pos (-squareSum z*t)).le
  dsimp [integrand]
  nlinarith

theorem dose_lower_signed {z : ℝ} (hz : z∈Icc (-(1/10):ℝ) (1/10)) :
    3/5<dose z 1 := by
  rw [← dose_integral]
  have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by norm_num : (0:ℝ)<1) (f:=fun _ ↦ (3/5:ℝ))
    continuousOn_const (by unfold integrand;fun_prop)
    (fun t ht ↦ (integrand_lower_signed hz ⟨ht.1.le,ht.2⟩).le)
    ⟨0,by norm_num,integrand_lower_signed hz (by norm_num)⟩
  simpa using h

theorem negative_preparation {z : ℝ} (hz : z∈Ico (-(1/10):ℝ) 0) :
    0<dose z 1 ∧ gap z< -(1/20) := by
  have hd := dose_lower_signed (z:=z) ⟨hz.1,by linarith [hz.2]⟩
  refine ⟨by linarith,?_⟩
  dsimp [gap]
  nlinarith [mul_neg_of_neg_of_pos hz.2 (by linarith : 0<dose z 1)]

def integrandSlope (z t : ℝ) : ℝ :=
  (1/20-4*z*t*(99/100+z/20))*Real.exp (-squareSum z*t) +
    (2*z*t)*Real.exp (-2*squareSum z*t)

theorem integrand_derivative (z t : ℝ) :
    HasDerivAt (fun y ↦ integrand y t) (integrandSlope z t) z := by
  have hS : HasDerivAt squareSum (4*z) z := by
    convert (hasDerivAt_const z (1/10)).add (((hasDerivAt_id z).pow 2).const_mul 2) using 1
    · rfl
    · simp
      ring
  have hA := (hasDerivAt_const z (99/100)).add ((hasDerivAt_id z).div_const 20)
  have h₁ := (hS.neg.mul_const t).exp
  have h₂ := ((hS.const_mul (-2)).mul_const t).exp
  have h := (hA.mul h₁).sub (h₂.const_mul (1/4))
  convert h using 1
  · rfl
  · dsimp only [integrandSlope, Pi.neg_apply, Pi.add_apply, id_eq]
    ring

theorem integrandSlope_lower {z t : ℝ} (hz : z ∈ Icc (0 : ℝ) (1/10))
    (ht : t ∈ Icc (0 : ℝ) 1) : -(2/5) ≤ integrandSlope z t := by
  have hS := squareSum_pos z
  have he₁ := (Real.exp_pos (-squareSum z*t)).le
  have he₂ := (Real.exp_pos (-2*squareSum z*t)).le
  have he₁u : Real.exp (-squareSum z*t) ≤ 1 := Real.exp_le_one_iff.mpr
    (by nlinarith [mul_nonneg hS.le ht.1])
  have hzt : 0 ≤ z*t ∧ z*t ≤ 1/10 :=
    ⟨mul_nonneg hz.1 ht.1, by nlinarith [mul_le_mul hz.2 ht.2 ht.1 (by norm_num : (0:ℝ) ≤ 1/10)]⟩
  have hA : 0 ≤ 99/100+z/20 ∧ 99/100+z/20 ≤ (995/1000 : ℝ) := by
    constructor <;> linarith [hz.1, hz.2]
  have hprod := mul_le_mul hzt.2 hA.2 hA.1 (by norm_num : (0:ℝ) ≤ 1/10)
  have hm : 0 ≤ (z*t)*(99/100+z/20) := mul_nonneg hzt.1 hA.1
  have hx := mul_le_mul_of_nonneg_left he₁u hm
  have hy := mul_nonneg hzt.1 he₂
  dsimp [integrandSlope]
  nlinarith

theorem weightedIntegrand_strictMono {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    StrictMonoOn (fun z ↦ 2*z*integrand z t) (Icc (0 : ℝ) (1/10)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (by unfold integrand squareSum; fun_prop)
  intro z hz
  have hz' : z ∈ Icc (0:ℝ) (1/10) := interior_subset hz
  have hd := ((hasDerivAt_id z).const_mul 2).mul (integrand_derivative z t)
  have hd' : HasDerivAt (fun y ↦ 2*y*integrand y t)
      (2*integrand z t+2*z*integrandSlope z t) z := by
    convert hd using 1
    · funext y
      rfl
    · simp only [id_eq, mul_one]
  rw [hd'.deriv]
  have hi := integrand_lower hz' ht
  have hs := integrandSlope_lower hz' ht
  have hm := mul_le_mul_of_nonneg_left hs hz'.1
  simp only [id_eq] at *
  nlinarith [hz'.2]

theorem gap_strictMono : StrictMonoOn gap (Icc (0 : ℝ) (1/10)) := by
  intro x hx y hy hxy
  have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by norm_num : (0:ℝ) < 1) (f := fun t ↦ 2*x*integrand x t)
    (g := fun t ↦ 2*y*integrand y t)
    (by unfold integrand; fun_prop) (by unfold integrand; fun_prop)
    (fun t ht ↦ (weightedIntegrand_strictMono ⟨ht.1.le,ht.2⟩ hx hy hxy).le)
    ⟨0, by norm_num, weightedIntegrand_strictMono (by norm_num) hx hy hxy⟩
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    dose_integral, dose_integral] at h
  dsimp [gap]
  linarith

theorem gap_continuous : Continuous gap := by
  unfold gap dose presence squareSum
  fun_prop (disch := intro z; nlinarith [sq_nonneg z])

/-- The unique comparison boundary is specified analytically, without
promoting the numerical root estimate to a premise. -/
theorem unique_boundary : ∃! z : ℝ, z ∈ Ioo (0 : ℝ) (1/10) ∧ gap z = 0 := by
  have hzero : gap 0 < 0 := by norm_num [gap]
  have hend : 0 < gap (1/10) := lt_trans (by norm_num) endpoint_gaps.1
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1/10)
    gap_continuous.continuousOn ⟨hzero.le,hend.le⟩
  have hz' : z ∈ Ioo (0:ℝ) (1/10) := by
    constructor
    · exact lt_of_le_of_ne hz.1 (by intro h; subst z; linarith)
    · exact lt_of_le_of_ne hz.2 (by intro h; subst z; linarith)
  refine ⟨z,⟨hz',he⟩,fun y hy ↦ ?_⟩
  exact gap_strictMono.injOn ⟨hy.1.1.le,hy.1.2.le⟩ hz (hy.2.trans he.symm)

/-- A score transfer with the printed uniform error confines every
possible reversal to the stated comparison band. -/
theorem transfer_band {z epsilon nativeGap : ℝ} (he : 0 ≤ epsilon)
    (herr : |nativeGap-gap z| ≤ 20002*epsilon) :
    (20002*epsilon < gap z → 0 < nativeGap) ∧
    (gap z < -20002*epsilon → nativeGap < 0) ∧
    (nativeGap*gap z ≤ 0 → |gap z| ≤ 20002*epsilon) := by
  have h := abs_le.mp herr
  refine ⟨fun hg ↦ by linarith,fun hg ↦ by linarith,?_⟩
  intro hr
  by_cases hg : 0 ≤ gap z
  · rw [abs_of_nonneg hg]
    by_cases hn : nativeGap ≤ 0
    · linarith
    · have hg' : gap z = 0 := by nlinarith
      rw [hg']
      positivity
  · rw [abs_of_neg (lt_of_not_ge hg)]
    by_cases hn : 0 ≤ nativeGap
    · linarith
    · nlinarith

end
end MindFormal.A630GameLearning.Comparison
