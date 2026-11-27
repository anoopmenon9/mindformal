import MindFormal.Chapters.Ch07Concepts.CoholdingTraceTail
set_option linter.style.header false

namespace MindFormal.ConceptPreparation
noncomputable section
open Set MeasureTheory

/-- CT1 C3's exact area lost to a single linear ramp. -/
theorem ramp_integral_lag {t₀ H : ℝ} (ht₀ : 0 < t₀) (hH : t₀ ≤ H) :
    (∫ t in (0 : ℝ)..H, 1 - ramp t₀ t) = t₀ / 2 := by
  have hcon : Continuous fun t : ℝ ↦ 1 - ramp t₀ t := continuous_const.sub (ramp_continuous t₀)
  have hI₀ : IntervalIntegrable (fun t ↦ 1 - ramp t₀ t) volume 0 t₀ :=
    hcon.intervalIntegrable 0 t₀
  have hI₁ : IntervalIntegrable (fun t ↦ 1 - ramp t₀ t) volume t₀ H :=
    hcon.intervalIntegrable t₀ H
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hI₀ hI₁
  have htail : (∫ t in t₀..H, 1 - ramp t₀ t) = 0 := by
    apply intervalIntegral.integral_zero_ae
    filter_upwards [] with t ht
    rw [uIoc_of_le hH] at ht
    rw [ramp_settled ht₀ ht.1.le, sub_self]
  have hhead : (∫ t in (0 : ℝ)..t₀, 1 - ramp t₀ t) = t₀ / 2 := by
    have heq : (∫ t in (0 : ℝ)..t₀, 1 - ramp t₀ t) =
        ∫ t in (0 : ℝ)..t₀, 1 - t / t₀ := by
      apply intervalIntegral.integral_congr
      intro t ht
      change 1 - ramp t₀ t = 1 - t / t₀
      rw [uIcc_of_le ht₀.le] at ht
      rw [ramp_linear ht₀ ht.2]
    have hd (t : ℝ) : HasDerivAt (fun t ↦ t - t ^ 2 / (2 * t₀)) (1 - t / t₀) t := by
      apply ((hasDerivAt_id t).sub
        (((hasDerivAt_id t).pow 2).div_const (2 * t₀))).congr_deriv
      dsimp only [id]
      field_simp
      ring
    rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
      ((by fun_prop : Continuous fun t : ℝ ↦ 1 - t / t₀).intervalIntegrable 0 t₀)]
    field_simp
    ring
  rw [← hsplit, htail, add_zero, hhead]

theorem trace_integral_lag_bound {lam t₀ H : ℝ} (hlam : 0 < lam)
    (ht₀ : 0 < t₀) (hH : t₀ ≤ H) :
    (∫ t in (0 : ℝ)..H, 1 - rampTrace lam t₀ t) ≤ t₀ / 2 + 1 / lam := by
  have h := rampTrace_integral_lag hlam ht₀ (ht₀.le.trans hH)
  rwa [ramp_integral_lag ht₀ hH] at h

/-- The full prediction writer contains z*f; its integrated deviation
from the constant-coholding comparison pays both nonzero ramp and trace tail. -/
theorem product_integral_lag_bound {lam t₀ H : ℝ} (hlam : 0 < lam)
    (ht₀ : 0 < t₀) (hH : t₀ ≤ H) :
    (∫ t in (0 : ℝ)..H, 1 - ramp t₀ t * rampTrace lam t₀ t) ≤ t₀ + 1 / lam := by
  have hHzero := ht₀.le.trans hH
  have hz : IntervalIntegrable (fun t ↦ 1 - ramp t₀ t) volume 0 H :=
    (continuous_const.sub (ramp_continuous t₀)).intervalIntegrable 0 H
  have hf : IntervalIntegrable (fun t ↦ 1 - rampTrace lam t₀ t) volume 0 H :=
    (continuous_const.sub (rampTrace_continuous lam t₀)).intervalIntegrable 0 H
  have hp : IntervalIntegrable (fun t ↦ 1 - ramp t₀ t * rampTrace lam t₀ t) volume 0 H :=
    (continuous_const.sub ((ramp_continuous t₀).mul
      (rampTrace_continuous lam t₀))).intervalIntegrable 0 H
  have h := intervalIntegral.integral_mono_on hHzero hp (hz.add hf)
    (fun t ht ↦ (ramp_product_lag hlam ht₀ ht.1).2)
  rw [intervalIntegral.integral_add hz hf, ramp_integral_lag ht₀ hH] at h
  linarith [trace_integral_lag_bound hlam ht₀ hH]

end
end MindFormal.ConceptPreparation
