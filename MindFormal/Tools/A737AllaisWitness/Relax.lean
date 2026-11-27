import MindFormal.Tools.ActivityConvolution
import MindFormal.Tools.A730ValueChoice.Race
set_option linter.style.header false

/-! Equation I's relaxation `x' = T − x` (rate one) in its convolution form,
restarted at an interior time: held, zero and nonnegative targets, upper
envelopes, and a target that is a shifted response target. Real analysis only. -/
namespace MindFormal.A737AllaisWitness
noncomputable section
open Set Real intervalIntegral MeasureTheory

/-- The restart identity: from time `a` the convolution decays its value at `a`
and adds the convolution of the target over `[a, t]`. -/
theorem expConv_restart {x₀ a t : ℝ} {T : ℝ → ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (hT : IntervalIntegrable T volume 0 t) :
    expConv 1 x₀ T t = exp (-(t - a)) * expConv 1 x₀ T a +
      ∫ w in a..t, exp (-(t - w)) * T w := by
  have hk : Continuous fun w : ℝ ↦ exp (1 * w) := by fun_prop
  have hs0 : uIcc 0 a ⊆ uIcc 0 t := by
    rw [uIcc_of_le ha, uIcc_of_le (ha.trans hat)]; exact Icc_subset_Icc le_rfl hat
  have hs1 : uIcc a t ⊆ uIcc 0 t := by
    rw [uIcc_of_le hat, uIcc_of_le (ha.trans hat)]; exact Icc_subset_Icc ha le_rfl
  have hi0 : IntervalIntegrable (fun w ↦ exp (1 * w) * T w) volume 0 a :=
    (hT.mono_set hs0).continuousOn_mul hk.continuousOn
  have hi1 : IntervalIntegrable (fun w ↦ exp (1 * w) * T w) volume a t :=
    (hT.mono_set hs1).continuousOn_mul hk.continuousOn
  have e1 : exp (-1 * t) = exp (-(t - a)) * exp (-1 * a) := by rw [← exp_add]; ring_nf
  have e2 : exp (-1 * t) * ∫ w in a..t, exp (1 * w) * T w =
      ∫ w in a..t, exp (-(t - w)) * T w := by
    rw [← intervalIntegral.integral_const_mul]
    refine integral_congr fun w _ ↦ ?_
    rw [← mul_assoc, ← exp_add]
    ring_nf
  simp only [expConv]
  rw [← integral_add_adjacent_intervals hi0 hi1]
  linear_combination (x₀ + 1 * ∫ w in (0 : ℝ)..a, exp (1 * w) * T w) * e1 + e2

theorem kernel_integral (a t : ℝ) : ∫ w in a..t, exp (-(t - w)) = 1 - exp (-(t - a)) := by
  have hd : ∀ w ∈ uIcc a t, HasDerivAt (fun w ↦ exp (w - t)) (exp (w - t)) w := by
    intro w _
    simpa using ((hasDerivAt_id w).sub_const t).exp
  have e : (fun w ↦ exp (-(t - w))) = fun w ↦ exp (w - t) := by funext w; rw [neg_sub]
  rw [e, integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun w ↦ exp (w - t)).intervalIntegrable a t)]
  simp [neg_sub]

/-- A held target `c` on `[a, t]`. -/
theorem expConv_held {x₀ a t c : ℝ} {T : ℝ → ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (hT : IntervalIntegrable T volume 0 t) (hc : ∀ w ∈ Ioo a t, T w = c) :
    expConv 1 x₀ T t = c + (expConv 1 x₀ T a - c) * exp (-(t - a)) := by
  rw [expConv_restart ha hat hT]
  have : ∫ w in a..t, exp (-(t - w)) * T w = ∫ w in a..t, exp (-(t - w)) * c := by
    refine integral_congr_ae ?_
    have hne' : ∀ᵐ w ∂(volume : Measure ℝ), w ≠ t := by
      rw [ae_iff]; simp
    filter_upwards [hne'] with w hne hwi
    rw [uIoc_of_le hat] at hwi
    rw [hc w ⟨hwi.1, lt_of_le_of_ne hwi.2 hne⟩]
  rw [this, intervalIntegral.integral_mul_const, kernel_integral]
  ring

/-- A nonnegative target on `[a, t]` keeps at least the decayed value. -/
theorem expConv_lower {x₀ a t : ℝ} {T : ℝ → ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (hT : IntervalIntegrable T volume 0 t) (h0 : ∀ w ∈ Icc a t, 0 ≤ T w) :
    exp (-(t - a)) * expConv 1 x₀ T a ≤ expConv 1 x₀ T t := by
  rw [expConv_restart ha hat hT]
  have : 0 ≤ ∫ w in a..t, exp (-(t - w)) * T w :=
    integral_nonneg hat fun w hw ↦ mul_nonneg (exp_pos _).le (h0 w hw)
  linarith

/-- A target at most `M` on `[a, t]` gives the upper envelope. -/
theorem expConv_upper {x₀ a t M : ℝ} {T : ℝ → ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (hT : IntervalIntegrable T volume 0 t) (hM : ∀ w ∈ Icc a t, T w ≤ M) :
    expConv 1 x₀ T t ≤ exp (-(t - a)) * expConv 1 x₀ T a + M * (1 - exp (-(t - a))) := by
  rw [expConv_restart ha hat hT]
  have hs1 : uIcc a t ⊆ uIcc 0 t := by
    rw [uIcc_of_le hat, uIcc_of_le (ha.trans hat)]; exact Icc_subset_Icc ha le_rfl
  have hTi : IntervalIntegrable (fun w ↦ exp (-(t - w)) * T w) volume a t :=
    (hT.mono_set hs1).continuousOn_mul
      (by fun_prop : Continuous fun w : ℝ ↦ exp (-(t - w))).continuousOn
  have : ∫ w in a..t, exp (-(t - w)) * T w ≤ ∫ w in a..t, M * exp (-(t - w)) :=
    integral_mono_on hat hTi
      ((by fun_prop : Continuous fun w : ℝ ↦ M * exp (-(t - w))).intervalIntegrable a t)
      fun w hw ↦ by rw [mul_comm M]; exact mul_le_mul_of_nonneg_left (hM w hw) (exp_pos _).le
  rw [intervalIntegral.integral_const_mul, kernel_integral] at this
  linarith

/-- From a zero value at `a`, a target that is a shifted response target
gives the shifted response reference. -/
theorem expConv_response {x₀ a t J Js g : ℝ} {T : ℝ → ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (hT : IntervalIntegrable T volume 0 t) (hzero : expConv 1 x₀ T a = 0)
    (hresp : ∀ w ∈ Ioo a t, T w = A730ValueChoice.respTarget J Js g (w - a)) :
    expConv 1 x₀ T t = A730ValueChoice.respRef J Js g (t - a) := by
  rw [expConv_restart ha hat hT, hzero, mul_zero, zero_add]
  have : ∫ w in a..t, exp (-(t - w)) * T w =
      ∫ w in a..t, exp (-((t - a) - (w - a))) * A730ValueChoice.respTarget J Js g (w - a) := by
    refine integral_congr_ae ?_
    have hne' : ∀ᵐ w ∂(volume : Measure ℝ), w ≠ t := by
      rw [ae_iff]; simp
    filter_upwards [hne'] with w hne hwi
    rw [uIoc_of_le hat] at hwi
    rw [hresp w ⟨hwi.1, lt_of_le_of_ne hwi.2 hne⟩]
    ring_nf
  rw [this, A730ValueChoice.respRef,
    intervalIntegral.integral_comp_sub_right
      (fun s ↦ exp (-((t - a) - s)) * A730ValueChoice.respTarget J Js g s) a]
  simp

end
end MindFormal.A737AllaisWitness
