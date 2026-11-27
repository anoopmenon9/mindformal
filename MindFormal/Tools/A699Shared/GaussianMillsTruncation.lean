import MindFormal.Tools.A699Shared.GaussianMillsBounds
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory

/-- Removing the part of the Gaussian mass beyond a finite endpoint costs
at most `1/(2ν)` after integration. The bound is uniform in both endpoints. -/
theorem gaussianTail_integral_correction {ν A B : ℝ} (hν : 0 < ν)
    (hA : 0 < A) (hB : 0 ≤ B) (hBA : B ≤ A) :
    0 ≤ gaussianTail ν A * (∫ u in (0 : ℝ)..B, Real.exp (ν * u ^ 2)) ∧
      gaussianTail ν A * (∫ u in (0 : ℝ)..B, Real.exp (ν * u ^ 2)) ≤ 1 / (2 * ν) := by
  have ht : 0 ≤ gaussianTail ν A := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  have hc : Continuous (fun u : ℝ ↦ Real.exp (ν * u ^ 2)) := by fun_prop
  have hi : 0 ≤ ∫ u in (0 : ℝ)..B, Real.exp (ν * u ^ 2) :=
    intervalIntegral.integral_nonneg hB (fun _ _ ↦ (Real.exp_pos _).le)
  refine ⟨mul_nonneg ht hi, ?_⟩
  have hb : (∫ u in (0 : ℝ)..B, Real.exp (ν * u ^ 2)) ≤
      A * Real.exp (ν * A ^ 2) := by
    have hh := intervalIntegral.integral_mono_on hB
      (hc.intervalIntegrable (μ := volume) 0 B)
      (intervalIntegrable_const (c := Real.exp (ν * A ^ 2)) (a := 0) (b := B))
      (fun u (hu : u ∈ Icc 0 B) ↦ Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left
          (by nlinarith [hu.1, hu.2, sq_nonneg (A - u)] : u ^ 2 ≤ A ^ 2) hν.le))
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hBA (Real.exp_pos _).le)
  have hm : gaussianMills ν A ≤ 1 / (2 * ν * A) :=
    sub_nonneg.mp (gaussianMills_error hν hA).1
  calc
    gaussianTail ν A * (∫ u in (0 : ℝ)..B, Real.exp (ν * u ^ 2)) ≤
        gaussianTail ν A * (A * Real.exp (ν * A ^ 2)) :=
      mul_le_mul_of_nonneg_left hb ht
    _ = A * gaussianMills ν A := by rw [gaussianMills]; ring
    _ ≤ A * (1 / (2 * ν * A)) := mul_le_mul_of_nonneg_left hm hA.le
    _ = 1 / (2 * ν) := by field_simp

end
end MindFormal.A699Shared
