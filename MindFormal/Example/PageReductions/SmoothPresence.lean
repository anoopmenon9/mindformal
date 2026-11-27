import MindFormal.Example.PageReductions.NativeBitFamily
import MindFormal.Example.PageReductions.ScalarContrast
import Mathlib.Analysis.Calculus.Deriv.MeanValue
set_option linter.style.header false

/-! The exact cubic presence in PAGE1 A7. Defining it by its continuous
clamped derivative makes the differentiability at the saturation point explicit. -/
namespace MindFormal.PageReductions.SmoothPresence
noncomputable section
open Set MeasureTheory

def clip (x : ℝ) : ℝ := min (max x 0) 1

def slope (x : ℝ) : ℝ := 6 * clip x * (1 - clip x)

def scalar (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, slope t

def presence (r : Unit → ℝ) : ℝ := scalar (r ())

theorem clip_bounds (x : ℝ) : 0 ≤ clip x ∧ clip x ≤ 1 :=
  ⟨le_min (le_max_right _ _) (by norm_num), min_le_right _ _⟩

theorem clip_lipschitz : LipschitzWith 1 clip :=
  (LipschitzWith.id.max_const 0).min_const 1

theorem slope_continuous : Continuous slope := by
  unfold slope
  exact (continuous_const.mul clip_lipschitz.continuous).mul
    (continuous_const.sub clip_lipschitz.continuous)

theorem slope_local : LocallyLipschitz slope :=
  localLipschitz_real_mul
    (localLipschitz_real_mul (LocallyLipschitz.const 6) clip_lipschitz.locallyLipschitz)
    ((LocallyLipschitz.const 1).sub clip_lipschitz.locallyLipschitz)

theorem slope_bounds (x : ℝ) : 0 ≤ slope x ∧ slope x ≤ 6 := by
  obtain ⟨h0, h1⟩ := clip_bounds x
  constructor
  · exact mul_nonneg (mul_nonneg (by norm_num) h0) (by linarith)
  · dsimp [slope]
    nlinarith [sq_nonneg (clip x)]

theorem scalar_deriv (x : ℝ) : HasDerivAt scalar (slope x) x :=
  intervalIntegral.integral_hasDerivAt_right (slope_continuous.intervalIntegrable _ _)
    slope_continuous.aestronglyMeasurable.stronglyMeasurableAtFilter slope_continuous.continuousAt

theorem scalar_zero : scalar 0 = 0 := by simp [scalar]

theorem scalar_mono : Monotone scalar :=
  monotone_of_deriv_nonneg (fun x ↦ (scalar_deriv x).differentiableAt)
    (fun x ↦ by rw [(scalar_deriv x).deriv]; exact (slope_bounds x).1)

theorem scalar_lipschitz : LipschitzWith 6 scalar := by
  apply lipschitzWith_of_nnnorm_deriv_le (fun x ↦ (scalar_deriv x).differentiableAt)
  intro x
  rw [(scalar_deriv x).deriv]
  change ‖slope x‖ ≤ (6 : ℝ)
  simpa only [Real.norm_eq_abs, abs_of_nonneg (slope_bounds x).1] using (slope_bounds x).2

theorem scalar_cubic {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    scalar x = 3*x^2 - 2*x^3 := by
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ ↦ 3*t^2-2*t^3) (6*t*(1-t)) t := by
    convert (((hasDerivAt_id t).pow 2).const_mul 3).sub
      (((hasDerivAt_id t).pow 3).const_mul 2) using 1
    · rfl
    · dsimp; ring
  have he : scalar x = ∫ t in (0 : ℝ)..x, 6*t*(1-t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hx.1] at ht
    simp only [slope, clip, max_eq_left ht.1, min_eq_left (ht.2.trans hx.2)]
  rw [he, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
    ((by fun_prop : Continuous (fun t : ℝ ↦ 6*t*(1-t))).intervalIntegrable 0 x)]
  norm_num

theorem scalar_one : scalar 1 = 1 := by
  have h := scalar_cubic (x := 1) (by norm_num)
  norm_num at h
  exact h

theorem scalar_saturated {x : ℝ} (hx : 1 ≤ x) : scalar x = 1 := by
  have hz : (∫ t in (1 : ℝ)..x, slope t) = 0 := by
    apply intervalIntegral.integral_zero_ae
    filter_upwards [] with t ht
    rw [uIoc_of_le hx] at ht
    have ht' : 1 ≤ t := ht.1.le
    have hmin : clip t = 1 := min_eq_right (ht'.trans (le_max_left _ _))
    simp only [slope, hmin, sub_self, mul_zero]
  have hh := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (slope_continuous.intervalIntegrable 0 1) (slope_continuous.intervalIntegrable 1 x)
  change scalar 1 + (∫ t in (1 : ℝ)..x, slope t) = scalar x at hh
  rw [scalar_one, hz, add_zero] at hh
  exact hh.symm

theorem scalar_bounds {x : ℝ} (hx : 0 ≤ x) : 0 ≤ scalar x ∧ scalar x ≤ 1 := by
  refine ⟨by simpa only [scalar_zero] using scalar_mono hx, ?_⟩
  by_cases h : x ≤ 1
  · simpa only [scalar_one] using scalar_mono h
  · exact (scalar_saturated (le_of_not_ge h)).le

theorem presence_lipschitz : LipschitzWith 6 presence := by
  exact LipschitzWith.of_dist_le_mul fun x y ↦
    (scalar_lipschitz.dist_le_mul (x ()) (y ())).trans
      (mul_le_mul_of_nonneg_left (dist_le_pi_dist x y ()) (by norm_num))

theorem presence_deriv (r : Unit → ℝ) : HasFDerivAt presence
    (slope (r ()) • (ContinuousLinearMap.proj () : (Unit → ℝ) →L[ℝ] ℝ)) r :=
  (scalar_deriv (r ())).comp_hasFDerivAt r
    (ContinuousLinearMap.proj () : (Unit → ℝ) →L[ℝ] ℝ).hasFDerivAt

theorem presence_fderiv (r : Unit → ℝ) (hr : 0 ≤ r) :
    fderivWithin ℝ presence {r | 0 ≤ r} r =
      slope (r ()) • (ContinuousLinearMap.proj () : (Unit → ℝ) →L[ℝ] ℝ) :=
  (presence_deriv r).hasFDerivWithinAt.fderivWithin (orthant_uniqueDiffOn Unit r hr)

theorem derivative_regular :
    LipschitzOnBalls (fderivWithin ℝ presence {r | 0 ≤ r}) {r | 0 ≤ r} := by
  let L : ℝ →L[ℝ] ((Unit → ℝ) →L[ℝ] ℝ) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.proj ())
  have hg := L.lipschitzWith.locallyLipschitz.comp
    (slope_local.comp
      (ContinuousLinearMap.proj () : (Unit → ℝ) →L[ℝ] ℝ).lipschitzWith.locallyLipschitz)
  intro R hR
  obtain ⟨K, hK⟩ := lipschitzOnBalls_of_locallyLipschitz hg {r | 0 ≤ r} R hR
  refine ⟨K, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  rw [presence_fderiv x hx.1, presence_fderiv y hy.1]
  exact hK.dist_le_mul x hx y hy

theorem presence_order : (∀ r : Unit → ℝ, 0 ≤ r → 0 ≤ presence r) ∧
    MonotoneOn presence {r | 0 ≤ r} ∧ presence 0 = 0 := by
  exact ⟨fun r hr ↦ (scalar_bounds (hr ())).1,
    fun _ _ _ _ h ↦ scalar_mono (h ()), scalar_zero⟩

theorem presence_growth : PrimitiveGrowth presence {r | 0 ≤ r} :=
  primitiveGrowth_of_lipschitz presence_lipschitz _

end
end MindFormal.PageReductions.SmoothPresence
