import MindFormal.Tools.A699Shared.OUMeanPotential
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory

theorem ouMeanPotential_split (ν χ T α a x : ℝ) :
    ouMeanPotential ν χ T α x =
      ouMeanPotential ν χ T α a + ouMeanPotential ν χ T a x := by
  have hc := ouKernel_continuous ν χ T
  have h := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) x a) (hc.intervalIntegrable a α)
  dsimp only [ouMeanPotential]
  rw [← h]
  ring

/-- On the SI5 integration triangle, the exponent difference is bounded
by the upper endpoint barrier. Below the target its sign is nonpositive;
this prevents an invalid full-Gaussian bound on that part of the interval. -/
theorem ou_triangle_exponent {T a z w : ℝ} (hz : z ≤ a) (hw : w ≤ z) :
    (z - T) ^ 2 - (w - T) ^ 2 ≤ (a - T) ^ 2 := by
  by_cases hzT : z ≤ T
  · nlinarith [mul_nonneg (sub_nonneg.mpr hw)
      (show 0 ≤ 2 * T - z - w by linarith), sq_nonneg (a - T)]
  · have hTz : T ≤ z := (lt_of_not_ge hzT).le
    nlinarith [mul_nonneg (show 0 ≤ a - z by linarith)
      (show 0 ≤ a + z - 2 * T by linarith), sq_nonneg (w - T)]

theorem ouKernel_endpoint_upper {ν χ T a z : ℝ} (hν : 0 ≤ ν)
    (hz : 0 ≤ z) (hza : z ≤ a) :
    ouKernel ν χ T z ≤ a * Real.exp (ν * (a - T) ^ 2 / χ ^ 2) := by
  rw [ouKernel, ouMass, ← intervalIntegral.integral_const_mul]
  have hg : Continuous (fun w : ℝ ↦
      ouScale ν χ T z * Real.exp (-(ν * (w - T) ^ 2 / χ ^ 2))) := by fun_prop
  have hb : (∫ w in (0 : ℝ)..z,
      ouScale ν χ T z * Real.exp (-(ν * (w - T) ^ 2 / χ ^ 2))) ≤
        ∫ _ in (0 : ℝ)..z, Real.exp (ν * (a - T) ^ 2 / χ ^ 2) := by
    apply intervalIntegral.integral_mono_on hz (hg.intervalIntegrable _ _)
      intervalIntegrable_const
    intro w hw
    rw [ouScale, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have he : ν * (z - T) ^ 2 / χ ^ 2 + -(ν * (w - T) ^ 2 / χ ^ 2) =
        (ν / χ ^ 2) * ((z - T) ^ 2 - (w - T) ^ 2) := by ring
    rw [he]
    convert mul_le_mul_of_nonneg_left (ou_triangle_exponent hza hw.2)
      (div_nonneg hν (sq_nonneg χ)) using 1
    ring
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right hza (Real.exp_pos _).le)

/-- A finite explicit upper bound on the part of the mean below any
chosen endpoint. It keeps the full exponent difference, so it also covers
starts below the target and the zero-target branch. -/
theorem ouMeanPotential_upper {ν χ T a x : ℝ} (hν : 0 ≤ ν)
    (hx : 0 ≤ x) (hxa : x ≤ a) :
    ouMeanPotential ν χ T a x ≤
      (2 * a ^ 2 / χ ^ 2) * Real.exp (ν * (a - T) ^ 2 / χ ^ 2) := by
  have ha : 0 ≤ a := hx.trans hxa
  have hc := ouKernel_continuous ν χ T
  have hi : (∫ z in x..a, ouKernel ν χ T z) ≤
      (a - x) * (a * Real.exp (ν * (a - T) ^ 2 / χ ^ 2)) := by
    have h := intervalIntegral.integral_mono_on hxa (hc.intervalIntegrable (μ := volume) _ _)
      (intervalIntegrable_const (b := a) (a := x)
        (c := a * Real.exp (ν * (a - T) ^ 2 / χ ^ 2)))
      (fun z hz ↦ ouKernel_endpoint_upper hν (hx.trans hz.1) hz.2)
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using h
  have hp : 0 ≤ 2 / χ ^ 2 := div_nonneg (by norm_num) (sq_nonneg χ)
  calc
    ouMeanPotential ν χ T a x ≤
        (2 / χ ^ 2) * ((a - x) * (a * Real.exp (ν * (a - T) ^ 2 / χ ^ 2))) :=
      mul_le_mul_of_nonneg_left hi hp
    _ ≤ (2 / χ ^ 2) * (a * (a * Real.exp (ν * (a - T) ^ 2 / χ ^ 2))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (sub_le_self a hx)
        (mul_nonneg ha (Real.exp_pos _).le)) hp
    _ = _ := by ring

end
end MindFormal.A699Shared
