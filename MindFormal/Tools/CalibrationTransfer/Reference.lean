import MindFormal.Tools.CalibrationTransfer.Profile
set_option linter.style.header false

namespace MindFormal.CalibrationTransfer
noncomputable section
open Set MeasureTheory

/-- The deterministic comparison is the explicit convolution. -/
def convolutionCurve {H : ℝ} (hH : 0 ≤ H) (ν start : ℝ) (T : ℝ → ℝ)
    (hT : IntervalIntegrable T volume 0 H) : C(HorizonTime H, ℝ) :=
  ⟨fun s ↦ expConv ν start T s,
    (by
      have hc := (expConv_integral (ν := ν) (x₀ := start) hH hT).1.continuousOn
      rw [uIcc_of_le hH] at hc
      exact hc.comp_continuous continuous_subtype_val fun s ↦ s.property)⟩

theorem convolutionCurve_nonneg {H ν start : ℝ} (hH : 0 ≤ H) (hν : 0 ≤ ν)
    (hs : 0 ≤ start) (T : ℝ → ℝ) (hT : IntervalIntegrable T volume 0 H)
    (hTnn : ∀ s, 0 ≤ T s) (t : HorizonTime H) :
    0 ≤ convolutionCurve hH ν start T hT t := by
  change 0 ≤ Real.exp (-ν * (t : ℝ)) *
    (start + ν * ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (ν * s) * T s)
  apply mul_nonneg (Real.exp_pos _).le
  apply add_nonneg hs
  apply mul_nonneg hν
  exact intervalIntegral.integral_nonneg t.property.1 fun s _ ↦
    mul_nonneg (Real.exp_pos _).le (hTnn s)

theorem convolutionCurve_zero {H : ℝ} (hH : 0 ≤ H) (ν start : ℝ) (T : ℝ → ℝ)
    (hT : IntervalIntegrable T volume 0 H) :
    convolutionCurve hH ν start T hT ⟨0, le_rfl, hH⟩ = start :=
  expConv_zero ν start T

/-- A compatible unreflected comparison solves the normal equation with
both normal pushes zero. This includes the usual nonnegative half-line. -/
theorem convolution_dynamics {H : ℝ} (hH : 0 ≤ H) (ν start : ℝ) (T : ℝ → ℝ)
    (hT : IntervalIntegrable T volume 0 H) (lo hi : Option ℝ)
    (hl : ∀ a, lo = some a → ∀ t : HorizonTime H, a ≤ expConv ν start T t)
    (hu : ∀ b, hi = some b → ∀ t : HorizonTime H, expConv ν start T t ≤ b) :
    Nonempty (NormalDynamics hH lo hi (convolutionCurve hH ν start T hT) 0
      (fun s ↦ ν * (T s - (convolutionCurve hH ν start T hT).IccExtend hH s))) := by
  let y := convolutionCurve hH ν start T hT
  have hy : IntervalIntegrable (fun s ↦ ν * (T s - y.IccExtend hH s)) volume 0 H :=
    (hT.sub ((y.IccExtend hH).continuous.intervalIntegrable 0 H)).const_mul ν
  refine ⟨⟨0, 0, monotone_const, monotone_const, hl, hu, fun _ ↦ rfl,
    fun _ ↦ rfl, fun _ _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ _ ↦ rfl, hy, ?_⟩⟩
  intro t
  have he := (expConv_integral (ν := ν) (x₀ := start) hH hT).2
    0 t le_rfl t.property.1 t.property.2
  have hI : (∫ s in (0 : ℝ)..(t : ℝ), ν * (T s - expConv ν start T s)) =
      ∫ s in (0 : ℝ)..(t : ℝ), ν * (T s - y.IccExtend hH s) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le t.property.1]
    intro s hs
    change ν * (T s - expConv ν start T s) = ν * (T s - y.IccExtend hH s)
    rw [ContinuousMap.coe_IccExtend,
      Set.IccExtend_of_mem hH y ⟨hs.1, hs.2.trans t.property.2⟩]
    rfl
  simp only [ContinuousMap.zero_apply, sub_self, add_zero]
  change expConv ν start T t = expConv ν start T 0 + _
  rw [← hI]
  linarith only [he]

/-- Same-domain deterministic references are unique. Supplying the
reference equation never supplies a comparison-error conclusion. -/
theorem reference_unique {H ν : ℝ} (hH : 0 ≤ H) (hν : 0 < ν) (lo hi : Option ℝ)
    (x y : C(HorizonTime H, ℝ)) (T : ℝ → ℝ) (hT : IntervalIntegrable T volume 0 H)
    (hx : NormalDynamics hH lo hi x 0 (fun s ↦ ν * (T s - x.IccExtend hH s)))
    (hy : NormalDynamics hH lo hi y 0 (fun s ↦ ν * (T s - y.IccExtend hH s)))
    (h0 : x ⟨0, le_rfl, hH⟩ = y ⟨0, le_rfl, hH⟩) : x = y := by
  ext t
  have hh := linear_tube (b := 0) (d0 := 0) hH hν lo hi x y 0 T T hx hy hT hT
    le_rfl le_rfl (by rw [h0]; simp) t (by intro s _; simp)
  simp only [sub_self, abs_zero, expConv, mul_zero, intervalIntegral.integral_zero,
    add_zero] at hh
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hh)

end
end MindFormal.CalibrationTransfer
