import Mathlib

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640Settings
noncomputable section
open Set MeasureTheory

theorem filter_mass (rate t : ℝ) :
    rate*(∫ s in (0:ℝ)..t, Real.exp (-rate*(t-s))) = 1-Real.exp (-rate*t) := by
  have hd (s : ℝ) : HasDerivAt (fun s ↦ Real.exp (-rate*(t-s)))
      (rate*Real.exp (-rate*(t-s))) s := by
    convert (((hasDerivAt_id s).const_sub t).const_mul (-rate)).exp using 1
    · ext x; rfl
    · dsimp only [id_eq]; ring
  have hi : IntervalIntegrable (fun s ↦ rate*Real.exp (-rate*(t-s))) volume 0 t :=
    (by fun_prop : Continuous (fun s : ℝ ↦ rate*Real.exp (-rate*(t-s)))).intervalIntegrable _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s) hi
  simpa [intervalIntegral.integral_const_mul] using h

theorem filtered_difference_bound {rate t D : ℝ} (hrate : 0 ≤ rate) (ht : 0 ≤ t)
    (f : ℝ → ℝ) (hf : Continuous f) (hD : ∀ s ∈ Icc 0 t, |f s| ≤ D) :
    |rate*(∫ s in (0:ℝ)..t, Real.exp (-rate*(t-s))*f s)| ≤
      (1-Real.exp (-rate*t))*D := by
  rw [abs_mul, abs_of_nonneg hrate]
  have hi : IntervalIntegrable (fun s ↦ |Real.exp (-rate*(t-s))*f s|) volume 0 t :=
    ((by fun_prop : Continuous (fun s : ℝ ↦ Real.exp (-rate*(t-s))*f s)).abs).intervalIntegrable _ _
  have hj : IntervalIntegrable (fun s ↦ Real.exp (-rate*(t-s))*D) volume 0 t :=
    (by fun_prop : Continuous (fun s : ℝ ↦ Real.exp (-rate*(t-s))*D)).intervalIntegrable _ _
  calc
    _ ≤ rate*(∫ s in (0:ℝ)..t, |Real.exp (-rate*(t-s))*f s|) :=
      mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs ht) hrate
    _ ≤ rate*(∫ s in (0:ℝ)..t, Real.exp (-rate*(t-s))*D) := by
      apply mul_le_mul_of_nonneg_left _ hrate
      apply intervalIntegral.integral_mono_on ht hi hj
      intro s hs
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (hD s hs) (Real.exp_pos _).le
    _ = _ := by rw [intervalIntegral.integral_mul_const, ← mul_assoc, filter_mass]

theorem held_filter (rate t X r : ℝ) :
    Real.exp (-rate*t)*r+rate*(∫ s in (0:ℝ)..t, Real.exp (-rate*(t-s))*X) =
      X+(r-X)*Real.exp (-rate*t) := by
  rw [intervalIntegral.integral_mul_const, ← mul_assoc, filter_mass]
  ring

theorem held_filter_rate_direction {rateLo rateHi t X r : ℝ}
    (hrate : rateLo ≤ rateHi) (ht : 0 ≤ t) :
    (X ≤ r → X+(r-X)*Real.exp (-rateHi*t) ≤ X+(r-X)*Real.exp (-rateLo*t)) ∧
    (r ≤ X → X+(r-X)*Real.exp (-rateLo*t) ≤ X+(r-X)*Real.exp (-rateHi*t)) := by
  have he : Real.exp (-rateHi*t) ≤ Real.exp (-rateLo*t) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  constructor <;> intro h
  · simpa only [add_comm] using add_le_add_left (mul_le_mul_of_nonneg_left he (sub_nonneg.mpr h)) X
  · simpa only [add_comm] using add_le_add_left (mul_le_mul_of_nonpos_left he (sub_nonpos.mpr h)) X

end
end MindFormal.A640Settings
