import MindFormal.Tools.A640SharedReports.ActivityBound
import MindFormal.Tools.ScalarRestart

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A881NativeBudgets
noncomputable section
open Set MeasureTheory

/-- Prefix budgets suffice: no noise bound after the endpoint is used. The
reference retains the complete moving target and the actual entering state. -/
theorem scalar_convolution_prefix_bound {H ν : ℝ} (hH : 0 ≤ H) (hν : 0 < ν)
    (x ξ : C(HorizonTime H, ℝ)) (T : ℝ → ℝ)
    (hT : IntervalIntegrable T volume 0 H) (hT0 : ∀ s ∈ Icc 0 H, 0 ≤ T s)
    (D : ScalarDynamics hH x ξ (fun s ↦ ν * (T s - x.IccExtend hH s)))
    {b : ℝ} (hb : 0 ≤ b) (t : HorizonTime H)
    (noise : ∀ u, u ≤ t → |ξ u - ξ ⟨0, le_rfl, hH⟩| ≤ b) :
    |x t - expConv ν (x ⟨0, le_rfl, hH⟩) T t| ≤ 2 * b := by
  obtain ⟨y, hy, hDy⟩ := A641Awareness.reference_dynamics hH hν
    (D.nonnegative _) T hT hT0
  have hh := A641Awareness.ordered_scalar_enclosure hH hν.le x y y ξ
    (fun s ↦ ν * (T s - x.IccExtend hH s))
    (fun s ↦ ν * (T s - expConv ν (x ⟨0, le_rfl, hH⟩) T s))
    (fun s ↦ ν * (T s - expConv ν (x ⟨0, le_rfl, hH⟩) T s))
    T T T D hDy hDy (fun s ↦ by
      change ν * (T s - Set.IccExtend hH x s) = ν * (T s - x s)
      rw [Set.IccExtend_val hH x s])
    (fun _ ↦ by rw [hy]) (fun _ ↦ by rw [hy])
    (by simp only [hy, expConv_zero, le_refl, and_self]) hb t
    (fun _ _ ↦ ⟨le_rfl, le_rfl⟩) noise
  rw [hy] at hh
  exact abs_le.mpr ⟨by linarith [hh.1], by linarith [hh.2]⟩

/-- The entering discrepancy decays at the same exponential rate as the
homogeneous equation; a target discrepancy is charged only through its kernel. -/
theorem expConv_sharp_error {ν x₀ y₀ t e₀ dT : ℝ} {T R : ℝ → ℝ}
    (hν : 0 < ν) (ht : 0 ≤ t)
    (hT : IntervalIntegrable T volume 0 t) (hR : IntervalIntegrable R volume 0 t)
    (he : |x₀ - y₀| ≤ e₀) (hd : ∀ u ∈ Icc 0 t, |T u - R u| ≤ dT) :
    |expConv ν x₀ T t - expConv ν y₀ R t| ≤
      e₀ * Real.exp (-ν * t) + dT * (1 - Real.exp (-ν * t)) := by
  have hc : Continuous (fun u ↦ Real.exp (-ν * (t - u))) := by fun_prop
  have hiT := hT.continuousOn_mul hc.continuousOn
  have hiR := hR.continuousOn_mul hc.continuousOn
  have hiD := (hT.sub hR).abs.continuousOn_mul hc.continuousOn
  have hdif : (∫ u in (0 : ℝ)..t, Real.exp (-ν * (t - u)) * T u) -
      (∫ u in (0 : ℝ)..t, Real.exp (-ν * (t - u)) * R u) =
      ∫ u in (0 : ℝ)..t, Real.exp (-ν * (t - u)) * (T u - R u) := by
    rw [← intervalIntegral.integral_sub hiT hiR]
    exact intervalIntegral.integral_congr fun u _ ↦ by ring
  have ha : |∫ u in (0 : ℝ)..t, Real.exp (-ν * (t - u)) * (T u - R u)| ≤
      ∫ u in (0 : ℝ)..t, Real.exp (-ν * (t - u)) * |T u - R u| := by
    refine (intervalIntegral.abs_integral_le_integral_abs ht).trans (le_of_eq ?_)
    exact intervalIntegral.integral_congr fun u _ ↦ by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have hm : (∫ u in (0 : ℝ)..t, Real.exp (-ν * (t - u)) * |T u - R u|) ≤
      ∫ u in (0 : ℝ)..t, Real.exp (-ν * (t - u)) * dT := by
    apply intervalIntegral.integral_mono_on ht hiD
      (hc.intervalIntegrable 0 t |>.mul_const dT)
    intro u hu
    exact mul_le_mul_of_nonneg_left (hd u hu) (Real.exp_pos _).le
  have hk : ν * (∫ u in (0 : ℝ)..t, Real.exp (-ν * (t - u)) * dT) =
      dT * (1 - Real.exp (-ν * t)) := by
    rw [intervalIntegral.integral_mul_const, mul_comm _ dT, ← mul_assoc,
      mul_comm ν dT, mul_assoc, expKernel_integral hν]
  have h0 : |Real.exp (-ν * t) * (x₀ - y₀)| ≤ e₀ * Real.exp (-ν * t) := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left he (Real.exp_pos (-ν * t)).le
  rw [expConv_eq, expConv_eq]
  have hr : Real.exp (-ν * t) * x₀ +
      ν * (∫ u in (0 : ℝ)..t, Real.exp (-ν * (t - u)) * T u) -
      (Real.exp (-ν * t) * y₀ +
      ν * ∫ u in (0 : ℝ)..t, Real.exp (-ν * (t - u)) * R u) =
      Real.exp (-ν * t) * (x₀ - y₀) +
      ν * ∫ u in (0 : ℝ)..t, Real.exp (-ν * (t - u)) * (T u - R u) := by
    rw [← hdif]
    ring
  rw [hr]
  apply (abs_add_le _ _).trans
  apply add_le_add h0
  rw [abs_mul, abs_of_pos hν]
  exact (mul_le_mul_of_nonneg_left (ha.trans hm) hν.le).trans_eq hk

/-- Sharp tracking for an arbitrary integrable reference, including switching
references. The physical reflection remains in the actual scalar equation. -/
theorem scalar_sharp_tracking {H ν : ℝ} (hH : 0 ≤ H) (hν : 0 < ν)
    (x ξ : C(HorizonTime H, ℝ)) (T R : ℝ → ℝ)
    (hT : IntervalIntegrable T volume 0 H) (hT0 : ∀ s ∈ Icc 0 H, 0 ≤ T s)
    (hR : IntervalIntegrable R volume 0 H)
    (D : ScalarDynamics hH x ξ (fun s ↦ ν * (T s - x.IccExtend hH s)))
    {y₀ e₀ dT b : ℝ} (hb : 0 ≤ b) (t : HorizonTime H)
    (he : |x ⟨0, le_rfl, hH⟩ - y₀| ≤ e₀)
    (hd : ∀ u ∈ Icc (0 : ℝ) (t : ℝ), |T u - R u| ≤ dT)
    (noise : ∀ u, u ≤ t → |ξ u - ξ ⟨0, le_rfl, hH⟩| ≤ b) :
    |x t - expConv ν y₀ R t| ≤
      e₀ * Real.exp (-ν * t) + dT * (1 - Real.exp (-ν * t)) + 4 * b := by
  have hi : uIcc (0 : ℝ) (t : ℝ) ⊆ uIcc (0 : ℝ) H := by
    rw [uIcc_of_le t.property.1, uIcc_of_le hH]
    exact Icc_subset_Icc le_rfl t.property.2
  have hc := expConv_sharp_error hν t.property.1 (hT.mono_set hi)
    (hR.mono_set hi) he hd
  have hn := scalar_convolution_prefix_bound hH hν x ξ T hT hT0 D hb t noise
  have hh := abs_sub_le (x t) (expConv ν (x ⟨0, le_rfl, hH⟩) T t)
    (expConv ν y₀ R t)
  linarith

/-- A one-sided lower target bound gives a one-sided activity envelope. No
upper target bound or symmetric discrepancy premise is required. -/
theorem scalar_lower_envelope {H ν : ℝ} (hH : 0 ≤ H) (hν : 0 < ν)
    (x ξ : C(HorizonTime H, ℝ)) (T : ℝ → ℝ)
    (hT : IntervalIntegrable T volume 0 H) (hT0 : ∀ s ∈ Icc 0 H, 0 ≤ T s)
    (D : ScalarDynamics hH x ξ (fun s ↦ ν * (T s - x.IccExtend hH s)))
    {L b : ℝ} (hb : 0 ≤ b) (t : HorizonTime H)
    (hL : ∀ u ∈ Icc (0 : ℝ) (t : ℝ), L ≤ T u)
    (noise : ∀ u, u ≤ t → |ξ u - ξ ⟨0, le_rfl, hH⟩| ≤ b) :
    Real.exp (-ν * t) * x ⟨0, le_rfl, hH⟩ + L * (1 - Real.exp (-ν * t)) - 4 * b ≤ x t := by
  have hi : uIcc (0 : ℝ) (t : ℝ) ⊆ uIcc (0 : ℝ) H := by
    rw [uIcc_of_le t.property.1, uIcc_of_le hH]
    exact Icc_subset_Icc le_rfl t.property.2
  have hl := expConv_mono hν t.property.1 (le_refl (x ⟨0, le_rfl, hH⟩))
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ L) volume 0 t)
    (hT.mono_set hi) hL
  have heq : expConv ν (x ⟨0, le_rfl, hH⟩) (fun _ ↦ L) t =
      Real.exp (-ν * t) * x ⟨0, le_rfl, hH⟩ + L * (1 - Real.exp (-ν * t)) := by
    rw [expConv_eq, intervalIntegral.integral_mul_const]
    linear_combination L * expKernel_integral hν (t : ℝ)
  have hn := (abs_le.mp (scalar_convolution_prefix_bound hH hν x ξ T hT hT0 D hb t noise)).1
  rw [heq] at hl
  linarith

/-- The upper envelope uses only the full target's upper bound. -/
theorem scalar_upper_envelope {H ν : ℝ} (hH : 0 ≤ H) (hν : 0 < ν)
    (x ξ : C(HorizonTime H, ℝ)) (T : ℝ → ℝ)
    (hT : IntervalIntegrable T volume 0 H) (hT0 : ∀ s ∈ Icc 0 H, 0 ≤ T s)
    (D : ScalarDynamics hH x ξ (fun s ↦ ν * (T s - x.IccExtend hH s)))
    {U b : ℝ} (hb : 0 ≤ b) (t : HorizonTime H)
    (hU : ∀ u ∈ Icc (0 : ℝ) (t : ℝ), T u ≤ U)
    (noise : ∀ u, u ≤ t → |ξ u - ξ ⟨0, le_rfl, hH⟩| ≤ b) :
    x t ≤ Real.exp (-ν * t) * x ⟨0, le_rfl, hH⟩ + U * (1 - Real.exp (-ν * t)) + 4 * b := by
  have hi : uIcc (0 : ℝ) (t : ℝ) ⊆ uIcc (0 : ℝ) H := by
    rw [uIcc_of_le t.property.1, uIcc_of_le hH]
    exact Icc_subset_Icc le_rfl t.property.2
  have hu := expConv_mono hν t.property.1 (le_refl (x ⟨0, le_rfl, hH⟩))
    (hT.mono_set hi)
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ U) volume 0 t) hU
  have heq : expConv ν (x ⟨0, le_rfl, hH⟩) (fun _ ↦ U) t =
      Real.exp (-ν * t) * x ⟨0, le_rfl, hH⟩ + U * (1 - Real.exp (-ν * t)) := by
    rw [expConv_eq, intervalIntegral.integral_mul_const]
    linear_combination U * expKernel_integral hν (t : ℝ)
  have hn := (abs_le.mp (scalar_convolution_prefix_bound hH hν x ξ T hT hT0 D hb t noise)).2
  rw [heq] at hu
  linarith

end
end MindFormal.A881NativeBudgets
