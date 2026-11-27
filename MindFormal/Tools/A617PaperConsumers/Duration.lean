import MindFormal.Tools.DampedVector
import MindFormal.Tools.OwnNoiseToolkit.SignedDose

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers
noncomputable section
open Set MeasureTheory OwnNoiseToolkit

def acquisitionBill (J L H : ℝ) : ℝ :=
  if L = 0 then J * H else J / L * (1 - Real.exp (-L * H))

theorem constant_loss_integral (J L H : ℝ) :
    (∫ s in (0 : ℝ)..H, Real.exp (-L * (H - s)) * J) = acquisitionBill J L H := by
  by_cases hL : L = 0
  · simp [hL, acquisitionBill, mul_comm]
  · have hd (x : ℝ) : HasDerivAt (fun s ↦ Real.exp (-L * (H - s)))
        (L * Real.exp (-L * (H - x))) x := by
      have h1 : HasDerivAt (fun s ↦ -L * (H - s)) L x := by
        have := ((hasDerivAt_const x H).sub (hasDerivAt_id x)).const_mul (-L)
        simpa using this
      simpa only [mul_comm] using h1.exp
    have hi : L * (∫ s in (0 : ℝ)..H, Real.exp (-L * (H - s))) = 1 - Real.exp (-L * H) := by
      rw [ ← intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
          ((by fun_prop : Continuous (fun s : ℝ ↦ L * Real.exp (-L * (H - s)))).intervalIntegrable
              _ _)]
      simp
    rw [intervalIntegral.integral_mul_const, acquisitionBill, ite_eq_right hL]
    apply (mul_left_cancel₀ hL)
    calc
      L * ((∫ s in (0 : ℝ)..H, Real.exp (-L * (H - s))) * J) =
          (L * (∫ s in (0 : ℝ)..H, Real.exp (-L * (H - s)))) * J := by ring
      _ = _ := by rw [hi]; field_simp

theorem nonnegative_loss_kernel_lower {μ : ℝ → ℝ} {L H s : ℝ}
    (hi : IntervalIntegrable μ volume 0 H) (hs : s ∈ Icc 0 H)
    (hμ : ∀ r ∈ Icc 0 H, 0 ≤ μ r ∧ μ r ≤ L) :
    Real.exp (-L * (H - s)) ≤ doseKernel μ H s := by
  apply (doseKernel_bounds hi hs (fun r hr ↦ ?_)).1
  rw [abs_of_nonneg (hμ r hr).1]
  exact (hμ r hr).2

theorem acquisition_forcing_lower {μ F : ℝ → ℝ} {J L H : ℝ}
    (hH : 0 ≤ H) (hJ : 0 ≤ J) (hi : IntervalIntegrable μ volume 0 H)
    (hF : IntervalIntegrable F volume 0 H)
    (hμ : ∀ s ∈ Icc 0 H, 0 ≤ μ s ∧ μ s ≤ L)
    (hforcing : ∀ s ∈ Icc 0 H, J ≤ F s) :
    acquisitionBill J L H ≤ ∫ s in (0 : ℝ)..H, doseKernel μ H s * F s := by
  rw [ ← constant_loss_integral]
  apply intervalIntegral.integral_mono_on hH
    ((by fun_prop : Continuous (fun s : ℝ ↦ Real.exp (-L * (H - s)) * J)).intervalIntegrable _ _)
    (hF.continuousOn_mul (doseKernel_continuousOn hi))
  intro s hs
  exact mul_le_mul (nonnegative_loss_kernel_lower hi hs hμ) (hforcing s hs) hJ
    (doseKernel_pos μ H s).le

theorem nonnegative_loss_noise {μ ξ : ℝ → ℝ} {b H : ℝ}
    (hH : 0 ≤ H) (hi : IntervalIntegrable μ volume 0 H)
    (hμ : ∀ s ∈ Icc 0 H, 0 ≤ μ s) (hξ : Continuous ξ)
    (hb : ∀ s ∈ Icc 0 H, |ξ s| ≤ b) :
    |ξ H - ∫ s in (0 : ℝ)..H, doseKernel μ H s * μ s * ξ s| ≤ 2 * b := by
  have h := damped_noise_bound hH hi hμ hξ.continuousOn
    (by simpa only [Real.norm_eq_abs] using hb)
  simp only [smul_eq_mul, Real.norm_eq_abs] at h
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb 0 ⟨le_rfl, hH⟩)
  have hr : 0 ≤ doseRetention μ H := (Real.exp_pos _).le
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith) hb0)

theorem duration_strict {J L H w b : ℝ} (hJ : 0 < J) (hL : 0 < L)
    (hgap : L * (w + 2 * b) < J)
    (hH : Real.log (J / (J - L * (w + 2 * b))) / L < H) :
    w < acquisitionBill J L H - 2 * b := by
  have hden : 0 < J - L * (w + 2 * b) := by linarith
  have hr : 0 < J / (J - L * (w + 2 * b)) := div_pos hJ hden
  have hl : Real.log (J / (J - L * (w + 2 * b))) < L * H := by
    have := (div_lt_iff₀ hL).mp hH
    nlinarith
  have he := Real.exp_lt_exp.mpr (neg_lt_neg hl)
  have hid : Real.exp (-Real.log (J / (J - L * (w + 2 * b)))) = (J - L * (w + 2 * b)) / J := by
    rw [Real.exp_neg, Real.exp_log hr]
    field_simp
  rw [hid] at he
  have hmul := (lt_div_iff₀ hJ).mp he
  rw [acquisitionBill, ite_eq_right hL.ne', div_mul_eq_mul_div]
  apply (lt_sub_iff_add_lt).mpr
  apply (lt_div_iff₀ hL).mpr
  have hmul' : Real.exp (-L * H) * J < J - L * (w + 2 * b) := by
    simpa only [neg_mul] using hmul
  nlinarith only [hmul']

end
end MindFormal.A617PaperConsumers
