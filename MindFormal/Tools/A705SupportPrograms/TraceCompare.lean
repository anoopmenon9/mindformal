import Mathlib

set_option linter.style.header false
set_option linter.style.longLine false

/-! D4 at rate one: a continuous trace whose increments integrate `x - r` is the exponential
average of its activity, so activity envelopes give two-sided trace envelopes. -/
namespace MindFormal.A705SupportPrograms
noncomputable section
open Set MeasureTheory intervalIntegral Real

/-- D4's rate-one solution formula on `[a, t]`, from the integral equation alone. -/
theorem trace_closed_form {x r : ℝ → ℝ} (hx : Continuous x) (hr : Continuous r) {a t : ℝ}
    (hat : a ≤ t) (he : ∀ s ∈ Icc a t, r s - r a = ∫ u in a..s, (x u - r u)) :
    r t = Real.exp (-(t - a)) * r a + ∫ s in a..t, Real.exp (-(t - s)) * x s := by
  let G : ℝ → ℝ := fun y ↦ r a + ∫ u in a..y, (x u - r u)
  have hxr : Continuous (fun u ↦ x u - r u) := hx.sub hr
  have hG (y : ℝ) : HasDerivAt G (x y - r y) y :=
    (hxr.integral_hasStrictDerivAt a y).hasDerivAt.const_add (r a)
  have hGr : ∀ y ∈ Icc a t, G y = r y := fun y hy ↦ by
    simp only [G, ← he y hy]; ring
  have hex : Continuous (fun u ↦ Real.exp u * x u) := Real.continuous_exp.mul hx
  let F : ℝ → ℝ := fun y ↦ Real.exp y * G y - ∫ u in a..y, Real.exp u * x u
  have hF (y : ℝ) : HasDerivAt F (Real.exp y * (G y - r y)) y := by
    have h1 := (Real.hasDerivAt_exp y).mul (hG y)
    have h2 := (hex.integral_hasStrictDerivAt a y).hasDerivAt
    convert h1.sub h2 using 1
    ring
  have hFc : ContinuousOn F (Icc a t) := fun y _ ↦ (hF y).continuousAt.continuousWithinAt
  have hconst := constant_of_has_deriv_right_zero hFc (fun y hy ↦ by
    have := (hF y).hasDerivWithinAt (s := Ici y)
    rwa [hGr y (Ico_subset_Icc_self hy), sub_self, mul_zero] at this) t ⟨hat, le_rfl⟩
  simp only [F, hGr t ⟨hat, le_rfl⟩, hGr a ⟨le_rfl, hat⟩, integral_same, sub_zero] at hconst
  have hpull : ∫ s in a..t, Real.exp (-(t - s)) * x s =
      Real.exp (-t) * ∫ s in a..t, Real.exp s * x s := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext s
    rw [show -(t - s) = -t + s by ring, Real.exp_add]
    ring
  rw [hpull, show -(t - a) = -t + a by ring, Real.exp_add]
  have ht : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  have : r t = Real.exp (-t) * (Real.exp t * r t) := by rw [← mul_assoc, ht, one_mul]
  rw [this]
  linear_combination Real.exp (-t) * hconst

/-- Two-sided D4 envelope: activity between two continuous envelopes on `[a, t]` keeps the
trace between their exponential averages. -/
theorem trace_between {x r lo hi : ℝ → ℝ} (hx : Continuous x) (hr : Continuous r)
    (hlo : Continuous lo) (hhi : Continuous hi) {a t : ℝ} (hat : a ≤ t)
    (he : ∀ s ∈ Icc a t, r s - r a = ∫ u in a..s, (x u - r u))
    (hb : ∀ s ∈ Icc a t, lo s ≤ x s ∧ x s ≤ hi s) :
    Real.exp (-(t - a)) * r a + ∫ s in a..t, Real.exp (-(t - s)) * lo s ≤ r t ∧
      r t ≤ Real.exp (-(t - a)) * r a + ∫ s in a..t, Real.exp (-(t - s)) * hi s := by
  rw [trace_closed_form hx hr hat he]
  have hc (f : ℝ → ℝ) (hf : Continuous f) :
      IntervalIntegrable (fun s ↦ Real.exp (-(t - s)) * f s) volume a t :=
    ((Real.continuous_exp.comp (continuous_const.sub continuous_id).neg).mul hf).intervalIntegrable _ _
  constructor
  · gcongr ?_ + ?_
    · exact le_rfl
    · exact intervalIntegral.integral_mono_on hat (hc lo hlo) (hc x hx) fun s hs ↦
        mul_le_mul_of_nonneg_left (hb s hs).1 (Real.exp_pos _).le
  · gcongr ?_ + ?_
    · exact le_rfl
    · exact intervalIntegral.integral_mono_on hat (hc x hx) (hc hi hhi) fun s hs ↦
        mul_le_mul_of_nonneg_left (hb s hs).2 (Real.exp_pos _).le

/-- The exponential average of a rising activity envelope `c(1 - e^{-ν(s-a)}) + e`. -/
theorem envelope_average (c e ν a t : ℝ) (hν : ν ≠ 1) :
    ∫ s in a..t, Real.exp (-(t - s)) * (c * (1 - Real.exp (-ν * (s - a))) + e) =
      (c + e) * (1 - Real.exp (-(t - a))) -
        c * (Real.exp (-(t - a)) * (Real.exp ((1 - ν) * (t - a)) - 1) / (1 - ν)) := by
  have hν' : (1 - ν) ≠ 0 := sub_ne_zero.mpr (Ne.symm hν)
  let F : ℝ → ℝ := fun s ↦ (c + e) * Real.exp (-(t - s)) -
    c * Real.exp (-(t - a)) * Real.exp ((1 - ν) * (s - a)) / (1 - ν)
  have hF (s : ℝ) : HasDerivAt F (Real.exp (-(t - s)) * (c * (1 - Real.exp (-ν * (s - a))) + e)) s := by
    have h1 : HasDerivAt (fun s ↦ Real.exp (-(t - s))) (Real.exp (-(t - s))) s := by
      have := ((hasDerivAt_id s).const_sub t).neg.exp
      simpa using this
    have h2 : HasDerivAt (fun s ↦ Real.exp ((1 - ν) * (s - a)))
        (Real.exp ((1 - ν) * (s - a)) * (1 - ν)) s := by
      have := (((hasDerivAt_id s).sub_const a).const_mul (1 - ν)).exp
      simpa using this
    have h := (h1.const_mul (c + e)).sub ((h2.const_mul (c * Real.exp (-(t - a)))).div_const (1 - ν))
    convert h using 1
    have he1 : Real.exp (-(t - a)) * Real.exp ((1 - ν) * (s - a)) =
        Real.exp (-(t - s)) * Real.exp (-ν * (s - a)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [← mul_assoc, mul_div_cancel_right₀ _ hν', mul_assoc c, he1]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hF s)
    (((Real.continuous_exp.comp (continuous_const.sub continuous_id).neg).mul
      (continuous_const.mul (continuous_const.sub (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const))))|>.add
          continuous_const)).intervalIntegrable _ _)]
  simp only [F, sub_self, mul_zero, Real.exp_zero, neg_zero]
  field_simp
  ring

end
end MindFormal.A705SupportPrograms
