import MindFormal.Tools.ScalarOU
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
set_option linter.style.header false

namespace MindFormal.ReflectedOU
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- The deterministic quadratic-variation clock of the integrating-factor driver. -/
def clock (ν G t : ℝ) : ℝ := G ^ 2 * (Real.exp (2 * ν * t) - 1) / (2 * ν)

/-- The physical endpoint scale, including the zero-time convention. -/
def chi (ν G t : ℝ) : ℝ := G * Real.sqrt ((1 - Real.exp (-2 * ν * t)) / (2 * ν))

theorem clock_zero (ν G : ℝ) : clock ν G 0 = 0 := by simp [clock]

theorem clock_pos {ν G t : ℝ} (hν : 0 < ν) (hG : 0 < G) (ht : 0 < t) :
    0 < clock ν G t := by
  unfold clock
  exact div_pos (mul_pos (sq_pos_of_pos hG)
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity)))) (by positivity)

theorem chi_zero (ν G : ℝ) : chi ν G 0 = 0 := by simp [chi]

theorem chi_pos {ν G t : ℝ} (hν : 0 < ν) (hG : 0 < G) (ht : 0 < t) :
    0 < chi ν G t := by
  unfold chi
  apply mul_pos hG
  exact Real.sqrt_pos.2 (div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr
    (by nlinarith))) (by positivity))

theorem chi_sq {ν G t : ℝ} (hν : 0 < ν) (ht : 0 ≤ t) :
    chi ν G t ^ 2 = G ^ 2 * (1 - Real.exp (-2 * ν * t)) / (2 * ν) := by
  have he : 0 ≤ (1 - Real.exp (-2 * ν * t)) / (2 * ν) :=
    div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))) (by positivity)
  rw [chi, mul_pow, Real.sq_sqrt he]
  ring

theorem clock_scaled {ν G t : ℝ} (hν : 0 < ν) (ht : 0 ≤ t) :
    Real.exp (-ν * t) ^ 2 * clock ν G t = chi ν G t ^ 2 := by
  rw [chi_sq hν ht, clock]
  have he : Real.exp (-ν*t)^2 * Real.exp (2*ν*t) = 1 := by
    rw [pow_two, ← Real.exp_add, ← Real.exp_add]
    convert Real.exp_zero using 1
    congr 1
    ring
  have hn : Real.exp (-ν*t)^2 = Real.exp (-2*ν*t) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  calc
    _ = G^2 * (Real.exp (-ν*t)^2 * Real.exp (2*ν*t) -
      Real.exp (-ν*t)^2) / (2*ν) := by ring
    _ = _ := by rw [he, hn]

/-- A continuous driver's integrating-factor transform, defined by ordinary integrals.
The extension is clamped to the working finite horizon. -/
def lift {H : ℝ} (hH : 0 ≤ H) (ν : ℝ) (w : C(HorizonTime H, ℝ)) :
    C(HorizonTime H, ℝ) :=
  ⟨fun t ↦ Real.exp (ν*t) * w t -
      ∫ s in (0 : ℝ)..(t : ℝ), ν * Real.exp (ν*s) * w.IccExtend hH s,
    (by
      have hc : Continuous (fun s : ℝ ↦ ν * Real.exp (ν*s) * w.IccExtend hH s) := by
        fun_prop
      exact (by fun_prop : Continuous (fun t : HorizonTime H ↦
        Real.exp (ν*t) * w t)).sub
          ((intervalIntegral.continuous_primitive (fun a b ↦ hc.intervalIntegrable a b)
            (a := (0 : ℝ))).comp continuous_subtype_val))⟩

theorem lift_zero {H : ℝ} (hH : 0 ≤ H) (ν : ℝ) (w : C(HorizonTime H, ℝ)) :
    lift hH ν w ⟨0, le_rfl, hH⟩ = w ⟨0, le_rfl, hH⟩ := by simp [lift]

/-- The elementary Volterra resolvent identity. No differentiability of the driver is
assumed: only the accumulated integral is differentiated. -/
theorem lift_resolvent {H : ℝ} (hH : 0 ≤ H) (ν : ℝ)
    (w : C(HorizonTime H, ℝ)) (t : HorizonTime H) :
    Real.exp (-ν*t) * lift hH ν w t +
      (∫ s in (0 : ℝ)..(t : ℝ), ν * Real.exp (-ν*s) *
        (lift hH ν w).IccExtend hH s) = w t := by
  let W := w.IccExtend hH
  let J : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, ν * Real.exp (ν*s) * W s
  let F : ℝ → ℝ := fun r ↦ Real.exp (-ν*r) * J r
  have hc : Continuous (fun s : ℝ ↦ ν * Real.exp (ν*s) * W s) := by
    dsimp [W]; fun_prop
  have hJ (r : ℝ) : HasDerivAt J (ν * Real.exp (ν*r) * W r) r :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have hF (r : ℝ) : HasDerivAt F (ν * (W r - F r)) r := by
    have hd := (((hasDerivAt_id r).const_mul (-ν)).exp.mul (hJ r))
    change HasDerivAt (fun s ↦ Real.exp (-ν*s)*J s) _ r
    apply hd.congr_deriv
    dsimp only [F, id_eq]
    simp only [mul_one]
    have he : Real.exp (-ν*r) * Real.exp (ν*r) = 1 := by
      rw [← Real.exp_add]; simp
    calc
      _ = -ν * (Real.exp (-ν*r)*J r) + ν * W r *
        (Real.exp (-ν*r)*Real.exp (ν*r)) := by ring
      _ = _ := by rw [he]; ring
  have hFc : Continuous F := by dsimp [F,J]; fun_prop
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ ↦ hF r) ((continuous_const.mul
      ((by dsimp [W]; fun_prop : Continuous W).sub hFc)).intervalIntegrable 0 (t : ℝ))
  have he (r : HorizonTime H) :
      Real.exp (-ν*r) * lift hH ν w r = w r - F r := by
    change Real.exp (-ν*r) * (Real.exp (ν*r)*w r - J r) = w r - F r
    dsimp only [F]
    have he : Real.exp (-ν*r) * Real.exp (ν*r) = 1 := by
      rw [← Real.exp_add]; simp
    rw [mul_sub, ← mul_assoc, he, one_mul]
  have hij : (∫ s in (0 : ℝ)..(t : ℝ), ν * Real.exp (-ν*s) *
      (lift hH ν w).IccExtend hH s) = F t := by
    have hF0 : F 0 = 0 := by simp [F,J]
    rw [hF0, sub_zero] at hi
    rw [← hi]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le t.property.1] at hr
    let s : HorizonTime H := ⟨r,hr.1,hr.2.trans t.property.2⟩
    change ν * Real.exp (-ν*r) * (lift hH ν w).IccExtend hH r = ν * (W r - F r)
    rw [show (lift hH ν w).IccExtend hH r = lift hH ν w s from
      Set.IccExtend_val hH (lift hH ν w) s]
    rw [mul_assoc, he s]
    rw [show W r = w s from Set.IccExtend_val hH w s]
  rw [hij, he]
  ring

end
end MindFormal.ReflectedOU
