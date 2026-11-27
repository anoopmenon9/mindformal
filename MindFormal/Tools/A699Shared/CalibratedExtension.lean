import MindFormal.Tools.A699Shared.CalibratedTransform
import Mathlib.Geometry.Manifold.PartitionOfUnity
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff

/-- A constructed globally C2 test agreeing with RC7's chart, including
both derivatives, on the entire physical interval. The positive calibrated
margin constructs the extension and its global derivative bound. This is
an Itô test extension only: no physical drift, loading or boundary changes.
Sol consumers use it on a path stopped at awareness, then substitute the
printed inverse-sine formula. No smooth-extension hypothesis is required. -/
theorem calibrated_smooth_extension {ν χ α T : ℝ}
    (hν : 0 < ν) (hα : 0 ≤ α) (hχ : Real.sqrt (2 * ν) * α < χ) (hT : 0 ≤ T) :
    ∃ f : ℝ → ℝ, ContDiff ℝ 2 f ∧ f 0 = 0 ∧
      (∀ x, |deriv f x| ≤ 1 / Real.sqrt ((χ ^ 2 - 2 * ν * α ^ 2) / 2)) ∧
      ∀ x ∈ Icc 0 α,
        f x = calibratedTransform ν χ T x ∧
        deriv f x = 1 / Real.sqrt (calibratedVariance ν χ T x) ∧
        deriv (deriv f) x =
          -2 * ν * (T - x) / Real.sqrt (calibratedVariance ν χ T x) ^ 3 := by
  let m := χ ^ 2 - 2 * ν * α ^ 2
  have hm : 0 < m := (calibrated_margin hν.le hα hχ).2
  have hcχ : 0 < χ := (calibrated_margin hν.le hα hχ).1
  have hmχ : m ≤ χ ^ 2 := by dsimp [m]; nlinarith [sq_nonneg α]
  have hV : Continuous (calibratedVariance ν χ T) := by
    unfold calibratedVariance
    fun_prop
  let S := {x : ℝ | m / 2 < calibratedVariance ν χ T x}
  let C := {x : ℝ | 3 * m / 4 ≤ calibratedVariance ν χ T x}
  have hS : IsOpen S := isOpen_lt continuous_const hV
  have hC : IsClosed C := isClosed_le continuous_const hV
  have hCS : C ⊆ S := fun x hx ↦ by dsimp [C, S] at *; linarith
  obtain ⟨ρ, hρ, hρrange, hρsupp, hρone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := 2) hS hC hCS
  have hρbounds (x : ℝ) : ρ x ∈ Icc 0 1 := hρrange ⟨x, rfl⟩
  let V : ℝ → ℝ := fun x ↦ ρ x * calibratedVariance ν χ T x + (1 - ρ x) * χ ^ 2
  have hVlower (x : ℝ) : m / 2 ≤ V x := by
    by_cases hz : ρ x = 0
    · dsimp only [V]
      rw [hz]
      nlinarith
    · have hx : x ∈ S := hρsupp ▸ (show x ∈ Function.support ρ from hz)
      have hr := hρbounds x
      change m / 2 < calibratedVariance ν χ T x at hx
      dsimp only [V]
      nlinarith [mul_nonneg hr.1 (sub_nonneg.2 hx.le),
        mul_nonneg (sub_nonneg.2 hr.2)
          (sub_nonneg.2 (show m / 2 ≤ χ ^ 2 from by linarith))]
  have hVp (x : ℝ) : 0 < V x := (half_pos hm).trans_le (hVlower x)
  have hVs : ContDiff ℝ 2 V := by
    dsimp only [V]
    apply (hρ.mul (by unfold calibratedVariance; fun_prop)).add
      ((contDiff_const.sub hρ).mul contDiff_const)
  let q : ℝ → ℝ := fun x ↦ 1 / Real.sqrt (V x)
  have hqs : ContDiff ℝ 2 q := contDiff_const.div
    (hVs.sqrt fun x ↦ ne_of_gt (hVp x)) (fun x ↦ ne_of_gt (Real.sqrt_pos.2 (hVp x)))
  let f : ℝ → ℝ := fun x ↦ ∫ y in 0..x, q y
  have hfd (x : ℝ) : HasDerivAt f (q x) x :=
    intervalIntegral.integral_hasDerivAt_right
      (hqs.continuous.intervalIntegrable 0 x)
      hqs.continuous.stronglyMeasurable.stronglyMeasurableAtFilter hqs.continuous.continuousAt
  have hfder : deriv f = q := funext fun x ↦ (hfd x).deriv
  have hfs : ContDiff ℝ 2 f := by
    rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hfd x).differentiableAt, ?_, ?_⟩
    · norm_num
    · rw [hfder]
      exact hqs.of_le (by norm_num)
  have hqeq (x : ℝ) (hx : x ∈ C) :
      q x = 1 / Real.sqrt (calibratedVariance ν χ T x) := by
    dsimp only [q, V]
    rw [(hρone x).1 hx]
    simp
  have hinside (x : ℝ) (hx : x ∈ Icc 0 α) : m ≤ calibratedVariance ν χ T x := by
    have h := (calibrated_variance_bounds (χ := χ) hν.le hα hT le_rfl hx.1).1
    simpa only [min_eq_left hx.2, m] using h
  refine ⟨f, hfs, by simp [f], ?_, ?_⟩
  · intro x
    rw [hfder]
    change |1 / Real.sqrt (V x)| ≤ _
    rw [abs_of_pos (one_div_pos.mpr (Real.sqrt_pos.mpr (hVp x)))]
    exact one_div_le_one_div_of_le (Real.sqrt_pos.2 (half_pos hm))
      (Real.sqrt_le_sqrt (hVlower x))
  · intro x hx
    have hxC : x ∈ C := by dsimp [C]; linarith [hinside x hx]
    have hv := calibrated_variance_pos hν.le hα hχ hT hx
    refine ⟨?_, ?_, ?_⟩
    · rw [calibrated_transform_integral hν hα hχ hT hx]
      apply intervalIntegral.integral_congr
      intro y hy
      have hy' : y ∈ Icc 0 α :=
        (Icc_subset_Icc le_rfl hx.2) (by simpa only [uIcc_of_le hx.1] using hy)
      exact hqeq y (by dsimp [C]; linarith [hinside y hy'])
    · rw [hfder]
      exact hqeq x hxC
    · have he : deriv f =ᶠ[𝓝 x] deriv (calibratedTransform ν χ T) := by
        have hn : 3 * m / 4 < calibratedVariance ν χ T x := by linarith [hinside x hx]
        filter_upwards [hV.continuousAt.eventually (lt_mem_nhds hn)] with y hy
        rw [hfder, hqeq y (show y ∈ C from hy.le),
          (hasDerivAt_calibratedTransform hν hcχ (by linarith)).deriv]
      exact ((hasDerivAt_calibratedTransform_deriv hν hcχ hv).congr_of_eventuallyEq he).deriv

end
end MindFormal.A699Shared
