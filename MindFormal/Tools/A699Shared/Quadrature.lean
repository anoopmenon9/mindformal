import MindFormal.Tools.MeasurableReflectedODE
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal Topology Nat

variable {I : Type*} [Fintype I] {H : ℝ}

/-- An ordinary Picard quadrature. Time may be merely measurable; no
derivative or sampled approximation of the input is used. -/
def quadrature (hH : 0 ≤ H) (b : ℝ → (I → ℝ) → I → ℝ)
    (hi : ∀ x : C(HorizonTime H, I → ℝ),
      IntervalIntegrable (fun t ↦ b t (x.IccExtend hH t)) volume 0 H)
    (start : I → ℝ) (x : C(HorizonTime H, I → ℝ)) :
    C(HorizonTime H, I → ℝ) :=
  ContinuousMap.const _ start + horizonPrimitive hH _ (hi x)

theorem quadrature_eq_unreflected (hH : 0 ≤ H) (b : ℝ → (I → ℝ) → I → ℝ)
    (hi : ∀ x : C(HorizonTime H, I → ℝ),
      IntervalIntegrable (fun t ↦ b t (x.IccExtend hH t)) volume 0 H)
    (start : I → ℝ) (x : C(HorizonTime H, I → ℝ)) :
    quadrature hH b hi start x = timeReflectedPicard hH (fun _ ↦ false) b hi start 0 x := by
  ext t i
  simp [quadrature, timeReflectedPicard, timeReflectedInput, productReflection, pathCoordinate]

theorem quadrature_integral_bound (hH : 0 ≤ H) (b : ℝ → (I → ℝ) → I → ℝ)
    (hi : ∀ x : C(HorizonTime H, I → ℝ),
      IntervalIntegrable (fun t ↦ b t (x.IccExtend hH t)) volume 0 H)
    {L : ℝ≥0} (hL : ∀ t ∈ Icc 0 H, LipschitzWith L (b t))
    (start : I → ℝ) (x y : C(HorizonTime H, I → ℝ)) (t : HorizonTime H)
    (D : ℝ → ℝ) (hDc : Continuous D)
    (hD : ∀ s : HorizonTime H, s ≤ t → ‖x s - y s‖ ≤ D s) :
    ‖quadrature hH b hi start x t - quadrature hH b hi start y t‖ ≤
      L * ∫ s in (0 : ℝ)..(t : ℝ), D s := by
  have hib (z : C(HorizonTime H, I → ℝ)) :
      IntervalIntegrable (fun s ↦ b s (z.IccExtend hH s)) volume 0 t :=
    (hi z).mono_set (by
      rw [uIcc_of_le t.property.1, uIcc_of_le hH]
      exact Icc_subset_Icc le_rfl t.property.2)
  change ‖(start + ∫ s in (0 : ℝ)..(t : ℝ), b s (x.IccExtend hH s)) -
    (start + ∫ s in (0 : ℝ)..(t : ℝ), b s (y.IccExtend hH s))‖ ≤ _
  rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub (hib x) (hib y),
    ← intervalIntegral.integral_const_mul]
  apply (intervalIntegral.norm_integral_le_integral_norm t.property.1).trans
  apply intervalIntegral.integral_mono_on t.property.1
    ((hib x).sub (hib y)).norm ((continuous_const.mul hDc).intervalIntegrable _ _)
  intro s hs
  let s' : HorizonTime H := ⟨s, hs.1, hs.2.trans t.property.2⟩
  rw [show x.IccExtend hH s = x s' from Set.IccExtend_val hH x s',
    show y.IccExtend hH s = y s' from Set.IccExtend_val hH y s', ← dist_eq_norm]
  exact ((hL s s'.property).dist_le_mul _ _).trans
    (mul_le_mul_of_nonneg_left (hD s' hs.2) L.coe_nonneg)

/-- Measurable-time quadratures have one continuous fixed point from
primitive global Lipschitz and zero-drift bounds. This is a constructed
solution; the fixed-point equation is an output. Local native applications
use their compact-patch coefficient extension. -/
theorem quadrature_exists_unique (hH : 0 ≤ H) (b : ℝ → (I → ℝ) → I → ℝ)
    (hm : Measurable (Function.uncurry b)) {L : ℝ≥0}
    (hL : ∀ t ∈ Icc 0 H, LipschitzWith L (b t)) (M : ℝ)
    (hM : ∀ t ∈ Icc 0 H, ‖b t 0‖ ≤ M) (start : I → ℝ) :
    let hi := timeDrift_intervalIntegrable hH b hm hL M hM
    ∃! x : C(HorizonTime H, I → ℝ), quadrature hH b hi start x = x := by
  simpa only [quadrature_eq_unreflected] using
    timeReflectedODE_global_lipschitz hH (fun _ ↦ false) b hm hL M hM start 0

/-- A bounded compact-patch extension gives a certified factorial error
for every ordinary Picard quadrature, including the constant zeroth one.
The bound is stronger than H3's exponential-tail allowance. It applies to
every fixed point, and `quadrature_exists_unique` constructs that point from
primitive measurable-time/Lipschitz data. -/
theorem quadrature_error (hH : 0 ≤ H) (b : ℝ → (I → ℝ) → I → ℝ)
    (hi : ∀ x : C(HorizonTime H, I → ℝ),
      IntervalIntegrable (fun t ↦ b t (x.IccExtend hH t)) volume 0 H)
    {L : ℝ≥0} (hL : ∀ t ∈ Icc 0 H, LipschitzWith L (b t))
    {M : ℝ} (hM : ∀ t ∈ Icc 0 H, ∀ z, ‖b t z‖ ≤ M)
    (start : I → ℝ) (x : C(HorizonTime H, I → ℝ))
    (hx : quadrature hH b hi start x = x) (j : ℕ) (t : HorizonTime H) :
    ‖x t - ((quadrature hH b hi start)^[j] (ContinuousMap.const _ start)) t‖ ≤
      M * (L : ℝ) ^ j * (t : ℝ) ^ (j + 1) / (j + 1)! := by
  induction j generalizing t with
  | zero =>
    rw [Function.iterate_zero_apply]
    have he := congrArg (fun f : C(HorizonTime H, I → ℝ) ↦ f t) hx
    change start + (∫ s in (0 : ℝ)..(t : ℝ), b s (x.IccExtend hH s)) = x t at he
    rw [← he]
    simp only [ContinuousMap.const_apply, add_sub_cancel_left, pow_zero, mul_one,
      zero_add, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := (t : ℝ))
      (C := M) (f := fun s ↦ b s (x.IccExtend hH s)) (fun s hs ↦ by
        rw [uIoc_of_le t.property.1] at hs
        exact hM s ⟨hs.1.le, hs.2.trans t.property.2⟩ _)
    simpa only [sub_zero, abs_of_nonneg t.property.1, mul_comm] using hb
  | succ j ih =>
    rw [Function.iterate_succ_apply', ← hx]
    apply (quadrature_integral_bound hH b hi hL start x _ t
      (fun s ↦ M * (L : ℝ) ^ j * s ^ (j + 1) / (j + 1)!)
      (by fun_prop) (fun s _ ↦ ih s)).trans_eq
    rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul, integral_pow]
    simp only [zero_pow (by omega : j + 1 + 1 ≠ 0), sub_zero,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    have hj : (j : ℝ) + 1 ≠ 0 := by positivity
    have hj' : (j : ℝ) + 1 + 1 ≠ 0 := by positivity
    have hf : (j ! : ℝ) ≠ 0 := by positivity
    field_simp

theorem quadrature_uniform_error (hH : 0 ≤ H) (b : ℝ → (I → ℝ) → I → ℝ)
    (hi : ∀ x : C(HorizonTime H, I → ℝ),
      IntervalIntegrable (fun t ↦ b t (x.IccExtend hH t)) volume 0 H)
    {L : ℝ≥0} (hL : ∀ t ∈ Icc 0 H, LipschitzWith L (b t))
    {M : ℝ} (hM : ∀ t ∈ Icc 0 H, ∀ z, ‖b t z‖ ≤ M)
    (start : I → ℝ) (x : C(HorizonTime H, I → ℝ))
    (hx : quadrature hH b hi start x = x) (j : ℕ) :
    ‖x - (quadrature hH b hi start)^[j] (ContinuousMap.const _ start)‖ ≤
      M * (L : ℝ) ^ j * H ^ (j + 1) / (j + 1)! := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, hH⟩ 0)
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  apply (quadrature_error hH b hi hL hM start x hx j t).trans
  have ht := t.property.1
  gcongr
  exact t.property.2

/-- Uniform convergence of the certified quadratures. There is no
time-continuity premise on the drift and no numerical event-time limit in
this statement. Native event rules must be applied to this exact limit. -/
theorem quadrature_tendsto (hH : 0 ≤ H) (b : ℝ → (I → ℝ) → I → ℝ)
    (hi : ∀ x : C(HorizonTime H, I → ℝ),
      IntervalIntegrable (fun t ↦ b t (x.IccExtend hH t)) volume 0 H)
    {L : ℝ≥0} (hL : ∀ t ∈ Icc 0 H, LipschitzWith L (b t))
    {M : ℝ} (hM : ∀ t ∈ Icc 0 H, ∀ z, ‖b t z‖ ≤ M)
    (start : I → ℝ) (x : C(HorizonTime H, I → ℝ))
    (hx : quadrature hH b hi start x = x) :
    Tendsto (fun j ↦ (quadrature hH b hi start)^[j] (ContinuousMap.const _ start))
      atTop (𝓝 x) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, hH⟩ 0)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
    (show Tendsto (fun j : ℕ ↦ M * H * (((L : ℝ) * H) ^ j / j !)) atTop (𝓝 0) from
      by simpa using (FloorSemiring.tendsto_pow_div_factorial_atTop
        ((L : ℝ) * H)).const_mul (M * H))
  rw [norm_sub_rev]
  apply (quadrature_uniform_error hH b hi hL hM start x hx j).trans
  calc
    _ = M * H * (((L : ℝ) * H) ^ j) / (j + 1)! := by
      rw [pow_succ, mul_pow]
      ring
    _ ≤ M * H * (((L : ℝ) * H) ^ j) / j ! := by
      gcongr
      omega
    _ = _ := by ring

end
end MindFormal.A699Shared
