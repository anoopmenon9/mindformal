import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.Deriv.Slope

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceiptTiming
noncomputable section
open MeasureTheory Set Filter

def cumulative (Δ : ℝ → ℝ) (t : ℝ) : ℝ := ∫ u in (0:ℝ)..t, Δ u

/-- W2.3 at the absolute-continuity scope, including the zero-total endpoint.
No monotonicity, positivity, variance or constant-presence premise is used. -/
theorem timing_parts {H : ℝ} (w Δ : ℝ → ℝ)
    (hw : AbsolutelyContinuousOnInterval w 0 H)
    (hΔ : IntervalIntegrable Δ volume 0 H)
    (htotal : cumulative Δ H = 0) :
    (∫ t in (0:ℝ)..H, w t * Δ t) =
      -∫ t in (0:ℝ)..H, deriv w t * cumulative Δ t := by
  have hJ : AbsolutelyContinuousOnInterval (cumulative Δ) 0 H :=
    hΔ.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  have hp := hw.integral_mul_deriv_eq_deriv_mul hJ
  have he : (∫ t in (0:ℝ)..H, w t * deriv (cumulative Δ) t) =
      ∫ t in (0:ℝ)..H, w t * Δ t := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hΔ.ae_hasDerivAt_integral] with t ht htH
    have hi : t ∈ uIcc (0:ℝ) H := uIoc_subset_uIcc htH
    change w t * deriv (fun x ↦ ∫ u in (0:ℝ)..x, Δ u) t = _
    rw [(ht hi 0 (by simp)).deriv]
  rw [he,htotal] at hp
  simpa [cumulative] using hp

/-- A nondecreasing absolutely continuous weight gives the weak timing direction.
The primitive derivative condition is stated a.e., permitting all AC weights. -/
theorem timing_nonnegative {H : ℝ} (hH : 0 ≤ H) (w Δ : ℝ → ℝ)
    (hw : AbsolutelyContinuousOnInterval w 0 H)
    (hΔ : IntervalIntegrable Δ volume 0 H)
    (htotal : cumulative Δ H = 0)
    (hw' : ∀ᵐ t, t ∈ Icc 0 H → 0 ≤ deriv w t)
    (hJ : ∀ t ∈ Icc 0 H, cumulative Δ t ≤ 0) :
    0 ≤ ∫ t in (0:ℝ)..H, w t * Δ t := by
  rw [timing_parts w Δ hw hΔ htotal]
  rw [← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_nonneg_of_ae_restrict hH
  filter_upwards [ae_restrict_of_ae hw',ae_restrict_mem measurableSet_Icc] with t ht htH
  exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (ht htH) (hJ t htH))

/-- Both complete arm errors must be paid, even on shared raw innovations. -/
theorem two_arm_error {F₁ F₂ R₁ R₂ e₁ e₂ : ℝ}
    (h₁ : |F₁-R₁| ≤ e₁) (h₂ : |F₂-R₂| ≤ e₂) :
    |(F₂-F₁)-(R₂-R₁)| ≤ e₁+e₂ := by
  calc
    _ = |(F₂-R₂)-(F₁-R₁)| := by congr 1; ring
    _ ≤ |F₂-R₂|+|F₁-R₁| := abs_sub _ _
    _ ≤ e₁+e₂ := by linarith

theorem native_positive {F₁ F₂ R₁ R₂ e₁ e₂ : ℝ}
    (h₁ : |F₁-R₁| ≤ e₁) (h₂ : |F₂-R₂| ≤ e₂)
    (hgap : e₁+e₂ < R₂-R₁) : F₁ < F₂ := by
  have h := (abs_le.mp (two_arm_error h₁ h₂)).1
  linarith

theorem native_negative {F₁ F₂ R₁ R₂ e₁ e₂ : ℝ}
    (h₁ : |F₁-R₁| ≤ e₁) (h₂ : |F₂-R₂| ≤ e₂)
    (hgap : R₂-R₁ < -(e₁+e₂)) : F₂ < F₁ := by
  have h := (abs_le.mp (two_arm_error h₁ h₂)).2
  linarith

end
end MindFormal.ReceiptTiming
