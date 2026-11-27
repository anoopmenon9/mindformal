import MindFormal.Tools.ActivityConvolution
set_option linter.style.header false

/-! The unit-rate exponential convolution of a target bounded by constants
on two consecutive open phases: the two-phase form of (20.5). -/

namespace MindFormal.A908NativePairs
noncomputable section
open Set MeasureTheory

theorem exp_kernel_integral (a b t : ℝ) :
    ∫ w in a..b, Real.exp (-1 * (t - w)) = Real.exp (-(t - b)) - Real.exp (-(t - a)) := by
  have hd : ∀ w ∈ uIcc a b, HasDerivAt (fun w ↦ Real.exp (-(t - w))) (Real.exp (-1 * (t
      - w))) w := by
    intro w _
    have h1 : HasDerivAt (fun w ↦ -(t - w)) 1 w := by
      have := ((hasDerivAt_id w).sub_const t)
      convert this using 1
      · funext x; simp
    convert h1.exp using 1; ring_nf
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun w ↦ Real.exp (-1 * (t - w))).intervalIntegrable _ _)]

theorem phase_integral_bounds {a b t L U : ℝ} {T : ℝ → ℝ} (hab : a ≤ b)
    (hT : IntervalIntegrable T volume a b) (h : ∀ w ∈ Ioo a b, L ≤ T w ∧ T w ≤ U) :
    L * (Real.exp (-(t - b)) - Real.exp (-(t - a))) ≤
        ∫ w in a..b, Real.exp (-1 * (t - w)) * T w ∧
      ∫ w in a..b, Real.exp (-1 * (t - w)) * T w ≤
        U * (Real.exp (-(t - b)) - Real.exp (-(t - a))) := by
  have hi : IntervalIntegrable (fun w ↦ Real.exp (-1 * (t - w)) * T w) volume a b :=
    hT.continuousOn_mul (by fun_prop)
  have hk (c : ℝ) : IntervalIntegrable (fun w ↦ Real.exp (-1 * (t - w)) * c) volume a b :=
    (by fun_prop : Continuous fun w ↦ Real.exp (-1 * (t - w)) * c).intervalIntegrable _ _
  have hc (c : ℝ) : ∫ w in a..b, Real.exp (-1 * (t - w)) * c =
      c * (Real.exp (-(t - b)) - Real.exp (-(t - a))) := by
    rw [intervalIntegral.integral_mul_const, exp_kernel_integral]; ring
  constructor
  · rw [← hc L]
    exact intervalIntegral.integral_mono_on_of_le_Ioo hab (hk L) hi
      (fun w hw ↦ mul_le_mul_of_nonneg_left (h w hw).1 (Real.exp_pos _).le)
  · rw [← hc U]
    exact intervalIntegral.integral_mono_on_of_le_Ioo hab hi (hk U)
      (fun w hw ↦ mul_le_mul_of_nonneg_left (h w hw).2 (Real.exp_pos _).le)

/-- Two phases: L₁ ≤ T ≤ U₁ on (0,t₁) and L₂ ≤ T ≤ U₂ on (t₁,t). -/
theorem expConv_two_phase {x₀ t₁ t L₁ U₁ L₂ U₂ : ℝ} {T : ℝ → ℝ} (h1 : 0 ≤ t₁) (h2 : t₁ ≤ t)
    (hT : IntervalIntegrable T volume 0 t)
    (hA : ∀ w ∈ Ioo 0 t₁, L₁ ≤ T w ∧ T w ≤ U₁) (hB : ∀ w ∈ Ioo t₁ t, L₂ ≤ T w ∧ T w ≤ U₂) :
    Real.exp (-t) * x₀ + L₁ * (Real.exp (-(t - t₁)) - Real.exp (-t)) +
        L₂ * (1 - Real.exp (-(t - t₁))) ≤ expConv 1 x₀ T t ∧
      expConv 1 x₀ T t ≤ Real.exp (-t) * x₀ + U₁ * (Real.exp (-(t - t₁)) - Real.exp (-t)) +
        U₂ * (1 - Real.exp (-(t - t₁))) := by
  have hT1 : IntervalIntegrable T volume 0 t₁ :=
    hT.mono_set (by rw [uIcc_of_le h1, uIcc_of_le (h1.trans h2)]; exact Icc_subset_Icc le_rfl h2)
  have hT2 : IntervalIntegrable T volume t₁ t :=
    hT.mono_set (by rw [uIcc_of_le h2, uIcc_of_le (h1.trans h2)]; exact Icc_subset_Icc h1 le_rfl)
  have p1 := phase_integral_bounds (t := t) h1 hT1 hA
  have p2 := phase_integral_bounds (t := t) h2 hT2 hB
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hT1.continuousOn_mul (by fun_prop : ContinuousOn (fun w ↦ Real.exp (-1 * (t - w))) _))
    (hT2.continuousOn_mul (by fun_prop : ContinuousOn (fun w ↦ Real.exp (-1 * (t - w))) _))
  rw [expConv_eq, ← hsplit]
  simp only [sub_zero, sub_self, neg_zero, Real.exp_zero, one_mul, neg_mul] at p1 p2 ⊢
  constructor <;> linarith [p1.1, p1.2, p2.1, p2.2]

end
end MindFormal.A908NativePairs
