import MindFormal.Tools.A617Judgment.Reflected
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Variation of constants for a continuous original driver. No derivative
or finite variation is required of that driver. -/
namespace MindFormal.A630TwoRaces
noncomputable section
open Set MeasureTheory ReflectedOU A617Judgment

theorem integral_split {H : ℝ} (hH : 0 ≤ H) (ν : ℝ) (T : ℝ → ℝ)
    (hT : IntervalIntegrable T volume 0 H)
    (x y z : C(HorizonTime H, ℝ)) (he : ∀ r, x r = y r + z r)
    (t : HorizonTime H) :
    (∫ s in (0 : ℝ)..(t : ℝ), ν * (T s - x.IccExtend hH s)) =
      (∫ s in (0 : ℝ)..(t : ℝ), ν * (T s - y.IccExtend hH s)) -
      (∫ s in (0 : ℝ)..(t : ℝ), ν * z.IccExtend hH s) := by
  have hTi := hT.mono_set (by
    rw [uIcc_of_le t.property.1, uIcc_of_le hH]
    exact Icc_subset_Icc le_rfl t.property.2)
  rw [← intervalIntegral.integral_sub
    ((hTi.sub ((y.IccExtend hH).continuous.intervalIntegrable _ _)).const_mul ν)
    (((z.IccExtend hH).continuous.intervalIntegrable _ _).const_mul ν)]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le t.property.1] at hs
  let r : HorizonTime H := ⟨s, hs.1, hs.2.trans t.property.2⟩
  dsimp only
  rw [show x.IccExtend hH s = x r from Set.IccExtend_val hH x r,
      show y.IccExtend hH s = y r from Set.IccExtend_val hH y r,
      show z.IccExtend hH s = z r from Set.IccExtend_val hH z r, he]
  ring

theorem linear_candidate {H : ℝ} (hH : 0 ≤ H) (ν x₀ : ℝ)
    (T : ℝ → ℝ) (hT : IntervalIntegrable T volume 0 H)
    (w : C(HorizonTime H, ℝ)) (t : HorizonTime H) :
    let y := targetBase hH ν x₀ T hT + decay ν (lift hH ν w)
    y t = x₀ + (∫ s in (0 : ℝ)..(t : ℝ), ν * (T s - y.IccExtend hH s)) + w t := by
  let b := targetBase hH ν x₀ T hT
  let z := decay ν (lift hH ν w)
  let y := b + z
  have hi := integral_split hH ν T hT y b z (fun _ ↦ rfl) t
  have hb := (expConv_integral hH hT (ν := ν) (x₀ := x₀)).2
    0 t le_rfl t.property.1 t.property.2
  rw [expConv_zero] at hb
  have hn := lift_resolvent hH ν w t
  have he : (∫ s in (0 : ℝ)..(t : ℝ), ν * z.IccExtend hH s) =
      ∫ s in (0 : ℝ)..(t : ℝ), ν * Real.exp (-ν*s) * (lift hH ν w).IccExtend hH s := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le t.property.1] at hs
    let r : HorizonTime H := ⟨s, hs.1, hs.2.trans t.property.2⟩
    dsimp only
    rw [show z.IccExtend hH s = z r from Set.IccExtend_val hH z r,
      show (lift hH ν w).IccExtend hH s = lift hH ν w r from
        Set.IccExtend_val hH (lift hH ν w) r]
    change ν * (Real.exp (-ν*s) * lift hH ν w r) = _
    ring
  have he' : (∫ s in (0 : ℝ)..(t : ℝ), ν * (T s - b.IccExtend hH s)) =
      ∫ s in (0 : ℝ)..(t : ℝ), ν * (T s - expConv ν x₀ T s) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le t.property.1] at hs
    let r : HorizonTime H := ⟨s, hs.1, hs.2.trans t.property.2⟩
    dsimp only
    rw [show b.IccExtend hH s = b r from Set.IccExtend_val hH b r]
    rfl
  rw [he, he'] at hi
  change b t + Real.exp (-ν*t)*lift hH ν w t = _
  change b t - x₀ = _ at hb
  rw [hi]
  linarith

theorem linear_formula {H : ℝ} (hH : 0 ≤ H) {ν : ℝ} (hν : 0 ≤ ν)
    (x₀ : ℝ) (T : ℝ → ℝ) (hT : IntervalIntegrable T volume 0 H)
    (x w : C(HorizonTime H, ℝ))
    (hx : ∀ t, x t = x₀ + (∫ s in (0 : ℝ)..(t : ℝ),
      ν * (T s - x.IccExtend hH s)) + w t) :
    ∀ t, x t = expConv ν x₀ T t + Real.exp (-ν*t) * lift hH ν w t := by
  let y := targetBase hH ν x₀ T hT + decay ν (lift hH ν w)
  let d : ℝ → ℝ := fun s ↦ x.IccExtend hH s - y.IccExtend hH s
  have hd : Continuous d := by dsimp [d]; fun_prop
  have he (t : HorizonTime H) : d t = -ν * ∫ s in (0 : ℝ)..(t : ℝ), d s := by
    have ht := hT.mono_set (by
      rw [uIcc_of_le t.property.1, uIcc_of_le hH]
      exact Icc_subset_Icc le_rfl t.property.2)
    have hi := intervalIntegral.integral_sub
      ((ht.sub ((x.IccExtend hH).continuous.intervalIntegrable _ _)).const_mul ν)
      ((ht.sub ((y.IccExtend hH).continuous.intervalIntegrable _ _)).const_mul ν)
    have hr : (fun s ↦ ν * (T s - x.IccExtend hH s) -
        ν * (T s - y.IccExtend hH s)) = fun s ↦ -ν * d s := by
      funext s; dsimp [d]; ring
    rw [hr, intervalIntegral.integral_const_mul] at hi
    have hy := linear_candidate hH ν x₀ T hT w t
    dsimp only [d]
    rw [show x.IccExtend hH t = x t from Set.IccExtend_val hH x t,
      show y.IccExtend hH t = y t from Set.IccExtend_val hH y t]
    linarith [hx t]
  have hg := le_mul_exp_of_le_add_integral (φ := fun s ↦ |d s|)
    (A := 0) (b := H) hν hd.abs (fun _ ↦ abs_nonneg _) (by
      intro s hs
      let t : HorizonTime H := ⟨s, hs⟩
      have hh := he t
      rw [hh, abs_mul, abs_neg, abs_of_nonneg hν]
      simpa only [zero_add] using mul_le_mul_of_nonneg_left
        (intervalIntegral.abs_integral_le_integral_abs hs.1 (f := d)) hν)
  intro t
  have hzero : d t = 0 := abs_eq_zero.mp (le_antisymm
    (by simpa only [zero_mul] using hg t t.property) (abs_nonneg _))
  dsimp only [d] at hzero
  rw [show x.IccExtend hH t = x t from Set.IccExtend_val hH x t,
    show y.IccExtend hH t = y t from Set.IccExtend_val hH y t] at hzero
  change x t = y t
  linarith

theorem lift_add {H : ℝ} (hH : 0 ≤ H) (ν : ℝ)
    (u v : C(HorizonTime H, ℝ)) : lift hH ν (u + v) = lift hH ν u + lift hH ν v := by
  ext t
  simp only [lift, ContinuousMap.coe_mk, ContinuousMap.add_apply]
  have hu : Continuous (fun s : ℝ ↦ ν * Real.exp (ν*s) * u.IccExtend hH s) := by fun_prop
  have hv : Continuous (fun s : ℝ ↦ ν * Real.exp (ν*s) * v.IccExtend hH s) := by fun_prop
  have he : (fun s ↦ ν * Real.exp (ν*s) * (u+v).IccExtend hH s) =
      fun s ↦ ν * Real.exp (ν*s) * u.IccExtend hH s +
        ν * Real.exp (ν*s) * v.IccExtend hH s := by
    funext s
    change ν * Real.exp (ν*s) * (u (projIcc 0 H hH s) + v (projIcc 0 H hH s)) =
      ν * Real.exp (ν*s) * u (projIcc 0 H hH s) +
        ν * Real.exp (ν*s) * v (projIcc 0 H hH s)
    ring
  rw [he, intervalIntegral.integral_add (hu.intervalIntegrable _ _) (hv.intervalIntegrable _ _)]
  ring

end
end MindFormal.A630TwoRaces
