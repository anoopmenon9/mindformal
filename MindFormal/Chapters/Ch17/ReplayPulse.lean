import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic
set_option linter.style.header false

namespace MindFormal.Replay
noncomputable section
open Set MeasureTheory

/-- SA5's expressly prescribed-presence, fixed-cue-value, innovation-free
comparison. This does not hold the actual native cue's own learning fixed. -/
theorem completed_pulse (C dC : ℝ → ℝ) {H : ℝ} (hH : 0 ≤ H)
    (hC : ContinuousOn C (Icc 0 H))
    (hd : ∀ t ∈ Ioo 0 H, HasDerivAt C (dC t) t)
    (hi : IntervalIntegrable dC volume 0 H)
    (ends : C 0 = 0 ∧ C H = 0) (e s varpi τ : ℝ) :
    (∫ t in (0 : ℝ)..H,
      (e * Real.exp (-varpi * t)) * (dC t - C t / τ) * s) =
      e * s * (varpi - 1 / τ) * ∫ t in (0 : ℝ)..H, Real.exp (-varpi * t) * C t := by
  have hw (t : ℝ) : HasDerivAt (fun t ↦ Real.exp (-varpi * t))
      (-varpi * Real.exp (-varpi * t)) t := by
    simpa only [id_eq, mul_one, mul_comm] using
      (((hasDerivAt_id t).const_mul (-varpi)).exp)
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (by fun_prop : ContinuousOn (fun t : ℝ ↦ Real.exp (-varpi * t)) (uIcc 0 H))
    (by simpa only [uIcc_of_le hH] using hC)
    (by simpa only [min_eq_left hH, max_eq_right hH] using fun t _ ↦ hw t)
    (by simpa only [min_eq_left hH, max_eq_right hH] using hd)
    ((by fun_prop : Continuous (fun t : ℝ ↦ -varpi * Real.exp (-varpi * t))).intervalIntegrable _ _)
    hi
  simp only [ends.1, ends.2, mul_zero, sub_self, zero_sub,
    mul_assoc, intervalIntegral.integral_const_mul] at he
  have hci : IntervalIntegrable C volume 0 H := hC.intervalIntegrable_of_Icc hH
  have split : (fun t ↦ (e * Real.exp (-varpi * t)) * (dC t - C t / τ) * s) =
      fun t ↦ (e * s) * (Real.exp (-varpi * t) * dC t -
        (Real.exp (-varpi * t) * C t) / τ) := by funext t; ring
  rw [split, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub
      (hi.continuousOn_mul (by fun_prop))
      ((hci.continuousOn_mul (by fun_prop)).div_const τ),
    intervalIntegral.integral_div, he]
  ring

theorem completed_pulse_sign (C dC : ℝ → ℝ) {H e s varpi τ : ℝ} (hH : 0 < H)
    (hC : ContinuousOn C (Icc 0 H))
    (hd : ∀ t ∈ Ioo 0 H, HasDerivAt C (dC t) t)
    (hi : IntervalIntegrable dC volume 0 H)
    (ends : C 0 = 0 ∧ C H = 0) (he : 0 < e) (hs : 0 < s)
    (nonnegative : ∀ t ∈ Icc 0 H, 0 ≤ C t)
    (nonzero : ∃ t ∈ Icc 0 H, C t ≠ 0) :
    let credit := ∫ t in (0 : ℝ)..H,
      (e * Real.exp (-varpi * t)) * (dC t - C t / τ) * s
    (0 < credit ↔ 1 / τ < varpi) ∧
      (credit < 0 ↔ varpi < 1 / τ) ∧ (credit = 0 ↔ varpi = 1 / τ) := by
  have hweighted : 0 < ∫ t in (0 : ℝ)..H, Real.exp (-varpi * t) * C t := by
    apply intervalIntegral.integral_pos hH
      ((by fun_prop : Continuous (fun t : ℝ ↦ Real.exp (-varpi * t))).continuousOn.mul hC)
    · intro t ht
      exact mul_nonneg (Real.exp_pos _).le (nonnegative t ⟨ht.1.le,ht.2⟩)
    · obtain ⟨t,ht,hne⟩ := nonzero
      exact ⟨t,ht,mul_pos (Real.exp_pos _) (lt_of_le_of_ne (nonnegative t ht) hne.symm)⟩
  dsimp only
  rw [completed_pulse C dC hH.le hC hd hi ends e s varpi τ]
  have hfactor := mul_pos (mul_pos he hs) hweighted
  constructor
  · constructor <;> intro h <;> nlinarith
  constructor
  · constructor <;> intro h <;> nlinarith
  · constructor <;> intro h <;> nlinarith

theorem completed_pulse_full (C dC : ℝ → ℝ) {H e s varpi τ : ℝ} (hH : 0 < H)
    (hC : ContinuousOn C (Icc 0 H))
    (hd : ∀ t ∈ Ioo 0 H, HasDerivAt C (dC t) t)
    (hi : IntervalIntegrable dC volume 0 H)
    (ends : C 0 = 0 ∧ C H = 0) (he : 0 < e) (hs : 0 < s)
    (nonnegative : ∀ t ∈ Icc 0 H, 0 ≤ C t)
    (nonzero : ∃ t ∈ Icc 0 H, C t ≠ 0) :
    let credit := ∫ t in (0 : ℝ)..H,
      (e * Real.exp (-varpi * t)) * (dC t - C t / τ) * s
    credit = e * s * (varpi - 1 / τ) *
      (∫ t in (0 : ℝ)..H, Real.exp (-varpi * t) * C t) ∧
    (0 < credit ↔ 1 / τ < varpi) ∧
      (credit < 0 ↔ varpi < 1 / τ) ∧ (credit = 0 ↔ varpi = 1 / τ) := by
  exact ⟨completed_pulse C dC hH.le hC hd hi ends e s varpi τ,
    completed_pulse_sign C dC hH hC hd hi ends he hs nonnegative nonzero⟩

end
end MindFormal.Replay
