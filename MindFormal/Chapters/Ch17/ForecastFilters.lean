import MindFormal.Tools.ActivityConvolution
set_option linter.style.header false

namespace MindFormal.ForecastNative
noncomputable section
open Set MeasureTheory

theorem first_filter {ν : ℝ} (hν : 0 < ν) (h t : ℝ) :
    expConv ν 0 (fun _ ↦ h) t = h * (1 - Real.exp (-ν * t)) := by
  rw [expConv_eq, mul_zero, zero_add, intervalIntegral.integral_mul_const]
  linear_combination h * expKernel_integral hν t

theorem second_filter {ν : ℝ} (hν : 0 < ν) (χ hL hR H : ℝ) :
    expConv ν 0 (fun t ↦ χ * (hL - hR) * (1 - Real.exp (-ν * t))) H =
      χ * (hL - hR) * (1 - (1 + ν * H) * Real.exp (-ν * H)) := by
  have fun_eq : (fun t ↦ Real.exp (-ν * (H - t)) *
      (χ * (hL - hR) * (1 - Real.exp (-ν * t)))) =
      fun t ↦ χ * (hL - hR) * Real.exp (-ν * (H - t)) -
        χ * (hL - hR) * Real.exp (-ν * H) := by
    funext t
    have he : Real.exp (-ν * (H - t)) * Real.exp (-ν * t) = Real.exp (-ν * H) := by
      rw [← Real.exp_add]
      congr 1
      ring
    linear_combination -(χ * (hL - hR)) * he
  rw [expConv_eq, mul_zero, zero_add, fun_eq,
    intervalIntegral.integral_sub
      ((by fun_prop : Continuous (fun t : ℝ ↦
        χ * (hL - hR) * Real.exp (-ν * (H - t)))).intervalIntegrable _ _)
      intervalIntegrable_const,
    intervalIntegral.integral_const_mul]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  linear_combination (χ * (hL - hR)) * expKernel_integral hν H

theorem two_stage_difference {ν : ℝ} (hν : 0 < ν)
    (χ hL hR H : ℝ) (background : ℝ → ℝ)
    (hb : IntervalIntegrable background volume 0 H) :
    expConv ν 0 (fun t ↦ background t + χ * expConv ν 0 (fun _ ↦ hL) t) H -
        expConv ν 0 (fun t ↦ background t + χ * expConv ν 0 (fun _ ↦ hR) t) H =
      χ * (hL - hR) * (1 - (1 + ν * H) * Real.exp (-ν * H)) := by
  simp_rw [first_filter hν]
  have hi (h : ℝ) : IntervalIntegrable (fun t ↦ Real.exp (ν * t) *
      (background t + χ * (h * (1 - Real.exp (-ν * t))))) volume 0 H :=
    (hb.add ((by fun_prop : Continuous (fun t : ℝ ↦
      χ * (h * (1 - Real.exp (-ν * t))))).intervalIntegrable _ _)).continuousOn_mul
      (by fun_prop)
  have he : expConv ν 0 (fun t ↦ background t + χ * (hL * (1 - Real.exp (-ν * t)))) H -
      expConv ν 0 (fun t ↦ background t + χ * (hR * (1 - Real.exp (-ν * t)))) H =
      expConv ν 0 (fun t ↦ χ * (hL - hR) * (1 - Real.exp (-ν * t))) H := by
    simp only [expConv, zero_add]
    rw [← mul_sub, ← mul_sub, ← intervalIntegral.integral_sub (hi hL) (hi hR)]
    congr 2
    apply intervalIntegral.integral_congr
    intro t _
    ring
  rw [he, second_filter hν]

theorem bracket_positive {ν H : ℝ} (hν : 0 < ν) (hH : 0 < H) :
    0 < 1 - (1 + ν * H) * Real.exp (-ν * H) := by
  have ht : ν * H ≠ 0 := (mul_pos hν hH).ne'
  have he : 1 + ν * H < Real.exp (ν * H) := by
    simpa [add_comm] using Real.add_one_lt_exp ht
  have hm := mul_lt_mul_of_pos_right he (Real.exp_pos (-ν * H))
  have hc : Real.exp (ν * H) * Real.exp (-ν * H) = 1 := by
    rw [← Real.exp_add]
    simp
  linarith

theorem bracket_derivative (ν H : ℝ) :
    HasDerivAt (fun t ↦ 1 - (1 + ν * t) * Real.exp (-ν * t))
      (ν ^ 2 * H * Real.exp (-ν * H)) H := by
  convert ((((hasDerivAt_id H).const_mul ν).const_add 1).mul
    (((hasDerivAt_id H).const_mul (-ν)).exp)).const_sub 1 using 1
  · funext t
    dsimp
  · dsimp
    ring

theorem forecast_comparison {ν H χ hL hR : ℝ} (hν : 0 < ν) (hH : 0 < H)
    (background : ℝ → ℝ)
    (hb : IntervalIntegrable background volume 0 H) :
    (expConv ν 0 (fun t ↦ background t + χ * expConv ν 0 (fun _ ↦ hL) t) H -
      expConv ν 0 (fun t ↦ background t + χ * expConv ν 0 (fun _ ↦ hR) t) H =
        χ * (hL - hR) * (1 - (1 + ν * H) * Real.exp (-ν * H))) ∧
    (0 < 1 - (1 + ν * H) * Real.exp (-ν * H)) ∧
    HasDerivAt (fun t ↦ 1 - (1 + ν * t) * Real.exp (-ν * t))
      (ν ^ 2 * H * Real.exp (-ν * H)) H ∧
    (0 < ν ^ 2 * H * Real.exp (-ν * H)) ∧
    (0 < χ → hR < hL →
      0 < χ * (hL - hR) * (1 - (1 + ν * H) * Real.exp (-ν * H))) := by
  exact ⟨two_stage_difference hν χ hL hR H background hb,
    bracket_positive hν hH, bracket_derivative ν H,
    mul_pos (mul_pos (sq_pos_of_pos hν) hH) (Real.exp_pos _),
    fun hχ gap ↦ mul_pos (mul_pos hχ (sub_pos.mpr gap)) (bracket_positive hν hH)⟩

end
end MindFormal.ForecastNative
