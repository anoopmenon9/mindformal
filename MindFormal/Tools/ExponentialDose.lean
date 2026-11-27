import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory

/-- The retained fraction at an integrable, possibly moving scalar loss rate. -/
def doseRetention (μ : ℝ → ℝ) (t : ℝ) : ℝ := Real.exp (-∫ s in (0:ℝ)..t, μ s)

/-- An integrable loss rate gives an absolutely continuous retained fraction
on its interval. No sign or continuity of the loss rate is assumed. -/
theorem doseRetention_ac {μ : ℝ → ℝ} {H : ℝ}
    (hμ : IntervalIntegrable μ volume 0 H) :
    AbsolutelyContinuousOnInterval (doseRetention μ) 0 H := by
  have hd := (hμ.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).neg
  obtain ⟨B, hB⟩ := isCompact_uIcc.exists_bound_of_continuousOn hd.continuousOn
  obtain ⟨K, hK⟩ := (Real.contDiff_exp (n := 1)).contDiffOn
    (s := Icc (-B) B) |>.exists_lipschitzOnWith (by norm_num) (convex_Icc _ _) isCompact_Icc
  exact hK.comp_absolutelyContinuousOnInterval (fun s hs ↦ by
    have hb := hB s hs
    rw [Real.norm_eq_abs, abs_le] at hb
    exact hb) hd

/-- The retained fraction solves its original integral equation. This is the
construction used to translate a relation row; the equation is proved from
the integrable loss rate rather than supplied as a premise. -/
theorem doseRetention_integral {μ : ℝ → ℝ} {H : ℝ}
    (hμ : IntervalIntegrable μ volume 0 H) :
    doseRetention μ H = 1 + ∫ s in (0:ℝ)..H, -μ s * doseRetention μ s := by
  have hd := (doseRetention_ac hμ).integral_deriv_eq_sub
  have he : ∀ᵐ s, s ∈ uIoc (0:ℝ) H →
      deriv (doseRetention μ) s = -μ s * doseRetention μ s := by
    filter_upwards [hμ.ae_hasDerivAt_integral] with s hs hsI
    have hh := ((hs (uIoc_subset_uIcc hsI) 0 left_mem_uIcc).neg).exp
    change HasDerivAt (doseRetention μ) _ s at hh
    rw [hh.deriv]
    dsimp [doseRetention]
    ring
  rw [intervalIntegral.integral_congr_ae he] at hd
  have h0 : doseRetention μ 0 = 1 := by simp [doseRetention]
  rw [h0] at hd
  linarith

/-- The realized propagation weight from s to t. -/
def doseKernel (μ : ℝ → ℝ) (t s : ℝ) : ℝ :=
  Real.exp (-(∫ r in (0 : ℝ)..t, μ r) + ∫ r in (0 : ℝ)..s, μ r)

theorem doseKernel_continuousOn {μ : ℝ → ℝ} {t : ℝ}
    (hμ : IntervalIntegrable μ volume 0 t) :
    ContinuousOn (doseKernel μ t) (uIcc 0 t) := by
  exact Real.continuous_exp.comp_continuousOn
    (continuousOn_const.add
      (hμ.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).continuousOn)

theorem doseKernel_pos (μ : ℝ → ℝ) (t s : ℝ) : 0 < doseKernel μ t s := Real.exp_pos _

theorem doseKernel_loss_integrable {μ : ℝ → ℝ} {t : ℝ}
    (hμ : IntervalIntegrable μ volume 0 t) :
    IntervalIntegrable (fun s ↦ doseKernel μ t s * μ s) volume 0 t :=
  hμ.continuousOn_mul (doseKernel_continuousOn hμ)

/-- The nonnegative weighting measure in the by-parts noise bill has
exact mass one minus the retained fraction. No stochastic premise enters. -/
theorem doseKernel_loss_mass {μ : ℝ → ℝ} {t : ℝ}
    (hμ : IntervalIntegrable μ volume 0 t) :
    (∫ s in (0 : ℝ)..t, doseKernel μ t s * μ s) = 1 - doseRetention μ t := by
  have he := doseRetention_integral hμ.neg
  simp only [doseRetention, Pi.neg_apply, intervalIntegral.integral_neg, neg_neg] at he
  have hmul := congrArg (fun z : ℝ ↦ Real.exp (-∫ s in (0 : ℝ)..t, μ s) * z) he
  have hi : (∫ s in (0 : ℝ)..t, doseKernel μ t s * μ s) =
      Real.exp (-∫ s in (0 : ℝ)..t, μ s) *
        ∫ s in (0 : ℝ)..t, μ s * Real.exp (∫ r in (0 : ℝ)..s, μ r) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s _
    dsimp [doseKernel]
    rw [Real.exp_add]
    ring
  rw [hi]
  have hinv : Real.exp (-∫ s in (0 : ℝ)..t, μ s) *
      Real.exp (∫ s in (0 : ℝ)..t, μ s) = 1 := by rw [← Real.exp_add]; simp
  rw [hinv] at hmul
  dsimp [doseRetention]
  linarith

theorem doseRetention_le_one {μ : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hμ : ∀ s ∈ Icc 0 t, 0 ≤ μ s) : doseRetention μ t ≤ 1 := by
  rw [doseRetention, Real.exp_le_one_iff]
  exact neg_nonpos.mpr (intervalIntegral.integral_nonneg ht hμ)

end
end MindFormal
