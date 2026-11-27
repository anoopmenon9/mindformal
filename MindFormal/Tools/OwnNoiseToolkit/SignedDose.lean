import MindFormal.Tools.ExponentialDose
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
set_option linter.style.header false

/-! Bounds for a signed exposure clock. These bounds retain realized
kernels, and make no mean-zero assertion after a random endpoint factor. -/
namespace MindFormal.OwnNoiseToolkit
noncomputable section
open Set MeasureTheory

theorem doseKernel_eq_tail {μ : ℝ → ℝ} {s t : ℝ}
    (hμ : IntervalIntegrable μ volume 0 t) (hs : s ∈ Icc 0 t) :
    doseKernel μ t s = Real.exp (-(∫ r in s..t, μ r)) := by
  have hi := intervalIntegral.integral_interval_sub_left hμ
    (hμ.mono_set (by
      rw [uIcc_of_le hs.1, uIcc_of_le (hs.1.trans hs.2)]
      exact Icc_subset_Icc le_rfl hs.2))
  unfold doseKernel
  congr 1
  linarith

theorem doseKernel_bounds {μ : ℝ → ℝ} {s t M : ℝ}
    (hμ : IntervalIntegrable μ volume 0 t) (hs : s ∈ Icc 0 t)
    (hM : ∀ r ∈ Icc 0 t, |μ r| ≤ M) :
    Real.exp (-M * (t-s)) ≤ doseKernel μ t s ∧
      doseKernel μ t s ≤ Real.exp (M * (t-s)) := by
  have hi : IntervalIntegrable μ volume s t := hμ.mono_set (by
    rw [uIcc_of_le hs.2, uIcc_of_le (hs.1.trans hs.2)]
    exact Icc_subset_Icc hs.1 le_rfl)
  have hu : (∫ r in s..t, μ r) ≤ (t-s)*M := by
    calc
      _ ≤ ∫ _r in s..t, M := intervalIntegral.integral_mono_on hs.2 hi
        (intervalIntegrable_const) (fun r hr ↦ (le_abs_self _).trans (hM r ⟨hs.1.trans hr.1,hr.2⟩))
      _ = _ := by simp
  have hl : (t-s)*(-M) ≤ ∫ r in s..t, μ r := by
    calc
      _ = ∫ _r in s..t, -M := by simp
      _ ≤ _ := intervalIntegral.integral_mono_on hs.2 (intervalIntegrable_const) hi
        (fun r hr ↦ (abs_le.mp (hM r ⟨hs.1.trans hr.1,hr.2⟩)).1)
  rw [doseKernel_eq_tail hμ hs]
  constructor <;> apply Real.exp_le_exp.mpr <;> linarith

/-- Total absolute loss bounds every realized forward propagation kernel. -/
theorem doseKernel_le_variation {μ : ℝ → ℝ} {s t J : ℝ}
    (hμ : IntervalIntegrable μ volume 0 t) (hs : s ∈ Icc 0 t)
    (hJ : (∫ r in (0 : ℝ)..t, |μ r|) ≤ J) : doseKernel μ t s ≤ Real.exp J := by
  rw [doseKernel_eq_tail hμ hs]
  apply Real.exp_le_exp.mpr
  have ha : |∫ r in s..t, μ r| ≤ ∫ r in (0 : ℝ)..t, |μ r| := by
    apply (intervalIntegral.abs_integral_le_integral_abs hs.2).trans
    exact intervalIntegral.integral_mono_interval hs.1 hs.2 le_rfl
      (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hμ.abs
  exact (neg_le_abs _).trans (ha.trans hJ)

/-- Pathwise noise bill for a signed clock, using its actual total variation. -/
theorem signed_noise_bound {μ ξ : ℝ → ℝ} {t b J : ℝ} (ht : 0 ≤ t)
    (hμ : IntervalIntegrable μ volume 0 t) (hξ : Continuous ξ)
    (hb : ∀ s ∈ Icc 0 t, |ξ s| ≤ b)
    (hJ : (∫ s in (0 : ℝ)..t, |μ s|) ≤ J) :
    |ξ t - ∫ s in (0 : ℝ)..t, doseKernel μ t s * μ s * ξ s| ≤
      b * (1 + J * Real.exp J) := by
  have hb0 : 0 ≤ b := (abs_nonneg (ξ 0)).trans (hb 0 ⟨le_rfl,ht⟩)
  have hi := ((doseKernel_loss_integrable hμ).mul_continuousOn hξ.continuousOn).abs
  have hu := hμ.abs.const_mul (Real.exp J * b)
  have hI : |∫ s in (0 : ℝ)..t, doseKernel μ t s * μ s * ξ s| ≤
      Real.exp J * b * J := by
    calc
      _ ≤ ∫ s in (0 : ℝ)..t, |doseKernel μ t s * μ s * ξ s| :=
        intervalIntegral.abs_integral_le_integral_abs ht
      _ ≤ ∫ s in (0 : ℝ)..t, (Real.exp J * b) * |μ s| := by
        apply intervalIntegral.integral_mono_on ht hi hu
        intro s hs
        rw [abs_mul, abs_mul, abs_of_pos (doseKernel_pos μ t s)]
        have he := mul_le_mul (doseKernel_le_variation hμ hs hJ) (hb s hs)
          (abs_nonneg _) (Real.exp_pos J).le
        nlinarith [mul_le_mul_of_nonneg_right he (abs_nonneg (μ s))]
      _ = Real.exp J * b * (∫ s in (0 : ℝ)..t, |μ s|) := by
        rw [intervalIntegral.integral_const_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hJ (mul_nonneg (Real.exp_pos J).le hb0)
  calc
    _ ≤ |ξ t| + |∫ s in (0 : ℝ)..t, doseKernel μ t s * μ s * ξ s| := abs_sub _ _
    _ ≤ b + Real.exp J * b * J := add_le_add (hb t ⟨ht,le_rfl⟩) hI
    _ = _ := by ring

end
end MindFormal.OwnNoiseToolkit
