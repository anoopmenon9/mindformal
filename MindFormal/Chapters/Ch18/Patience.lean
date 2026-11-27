import MindFormal.Chapters.Ch18.PatternCells
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Group.Integral
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.ReadPatterns
noncomputable section
open Set Filter MeasureTheory
open scoped Topology

/-- KM1.5's calibrated temporal comparison. The delivery of a value kind is
nonnegative (Equation III); the forecast is continuous at the initial time,
obeys the stated zero-residual ODE at positive times, and satisfies the
entry's transversality condition. Discounted integrability is derived, not
supplied, together with the infinite-horizon integral representation. -/
theorem prediction_integral (τ : ℝ) (forecast κ : ℝ → ℝ)
    (hcont : ContinuousWithinAt forecast (Ici 0) 0)
    (hode : ∀ t ∈ Ioi 0, HasDerivAt forecast (forecast t / τ - κ t) t)
    (hκ : ∀ t ∈ Ioi 0, 0 ≤ κ t)
    (hterminal : Tendsto (fun t ↦ Real.exp (-t / τ) * forecast t) atTop (𝓝 0)) :
    IntegrableOn (fun t ↦ Real.exp (-t / τ) * κ t) (Ioi 0) ∧
    forecast 0 = ∫ t in Ioi (0 : ℝ), Real.exp (-t / τ) * κ t := by
  have hc : ContinuousWithinAt (fun t ↦ Real.exp (-t / τ) * forecast t) (Ici 0) 0 :=
    (Real.continuous_exp.comp (continuous_id.neg.div_const τ)).continuousAt.continuousWithinAt.mul
      hcont
  have hd : ∀ t ∈ Ioi 0, HasDerivAt (fun s ↦ Real.exp (-s / τ) * forecast s)
      (-(Real.exp (-t / τ) * κ t)) t := by
    intro t ht
    convert (((hasDerivAt_id t).neg.div_const τ).exp).mul (hode t ht) using 1
    · rfl
    · dsimp
      ring
  have hn : ∀ t ∈ Ioi 0, -(Real.exp (-t / τ) * κ t) ≤ 0 :=
    fun t ht ↦ neg_nonpos.mpr (mul_nonneg (Real.exp_pos _).le (hκ t ht))
  have hi := integrableOn_Ioi_deriv_of_nonpos hc hd hn hterminal
  have he := integral_Ioi_of_hasDerivAt_of_nonpos hc hd hn hterminal
  refine ⟨?_, ?_⟩
  · convert hi.neg using 1
    ext t
    exact (neg_neg _).symm
  · simp only [integral_neg, neg_zero, zero_div, Real.exp_zero, one_mul, zero_sub] at he
    linarith

/-- The exact remaining KM1.5 ratio claim at L28a's stop. A short shape is
measurable, nonnegative, bounded, and supported in a finite delivery window.
Positive scale factors do not imply a nonzero common discounted integral.
This proposition is recorded, not assumed by any delivered result. -/
def ShiftedShapeRatio : Prop :=
  ∀ (τ R₀ R₁ d₀ d₁ L : ℝ) (φ : ℝ → ℝ),
    0 < τ → 0 < R₀ → 0 < R₁ → 0 ≤ d₀ → 0 ≤ d₁ → 0 < L →
    Measurable φ → (∀ t, 0 ≤ φ t) → (∃ M : ℝ, ∀ t, φ t ≤ M) →
    (∀ t, t ∉ Icc 0 L → φ t = 0) →
    (∫ t in Ioi (0 : ℝ), Real.exp (-t / τ) * (R₁ * φ (t - d₁))) /
      (∫ t in Ioi (0 : ℝ), Real.exp (-t / τ) * (R₀ * φ (t - d₀))) =
        (R₁ / R₀) * Real.exp (-(d₁ - d₀) / τ)

/-- The stop's counterexample satisfies even τ=1, R₁>R₀>0 and d₁>d₀≥0:
the admissible zero shape gives two zero values, whereas the claimed ratio
is 2 exp(-1)>0. No nonzero-factor premise has been silently added. -/
theorem shifted_shape_ratio_false : ¬ ShiftedShapeRatio := by
  intro h
  have he := h 1 1 2 0 1 1 (fun _ ↦ 0) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) measurable_const (fun _ ↦ le_rfl)
    ⟨0, fun _ ↦ le_rfl⟩ (fun _ _ ↦ rfl)
  norm_num at he

/-- The counterexample also meets the calibrated ODE and transversality;
zero delivery is allowed by κ(0)=0 and its forecast is identically zero. -/
theorem zero_shape_calibrated :
    Continuous (fun _ : ℝ ↦ (0 : ℝ)) ∧
    (∀ t : ℝ, HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (0 / 1 - 0) t) ∧
    Tendsto (fun t : ℝ ↦ Real.exp (-t / 1) * 0) atTop (𝓝 (0 : ℝ)) := by
  refine ⟨continuous_const, fun t ↦ ?_, ?_⟩
  · simpa using hasDerivAt_const t (0 : ℝ)
  · simp

/-- KM1.5's value of a scaled, delayed delivery shape, exactly the integral
in the original stop proposition. The calibrated forecast equals this value
by `prediction_integral`; no second forecast or action read is introduced. -/
def deliveryValue (φ : ℝ → ℝ) (τ R d : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-t / τ) * (R * φ (t - d))

/-- A measurable, nonnegative, bounded shape supported in the finite delivery
window is integrable. These are the original shape holds; positive total
delivery is not needed for this step. -/
theorem short_shape_integrable {φ : ℝ → ℝ} {L : ℝ}
    (hm : Measurable φ) (hn : ∀ t, 0 ≤ φ t)
    (hb : ∃ M : ℝ, ∀ t, φ t ≤ M) (hs : ∀ t, t ∉ Icc 0 L → φ t = 0) :
    Integrable φ := by
  obtain ⟨M, hM⟩ := hb
  have hi : IntegrableOn φ (Icc 0 L) :=
    IntegrableOn.of_bound measure_Icc_lt_top hm.aestronglyMeasurable.restrict M
      (Eventually.of_forall fun t ↦ by simpa [Real.norm_eq_abs, abs_of_nonneg (hn t)] using hM t)
  exact hi.integrable_of_forall_notMem_eq_zero hs

/-- KM1.5: for every positive patience parameter, discounted integrability
follows from the original measurable, nonnegative, bounded, short-shape
holds. On its support the discount is at most one. -/
theorem discounted_shape_integrable {φ : ℝ → ℝ} {L τ : ℝ} (hτ : 0 < τ)
    (hm : Measurable φ) (hn : ∀ t, 0 ≤ φ t)
    (hb : ∃ M : ℝ, ∀ t, φ t ≤ M) (hs : ∀ t, t ∉ Icc 0 L → φ t = 0) :
    Integrable (fun t ↦ Real.exp (-t / τ) * φ t) := by
  apply (short_shape_integrable hm hn hb hs).mono_nonneg
    (by fun_prop) (Eventually.of_forall fun t ↦ mul_nonneg (Real.exp_pos _).le (hn t))
  apply Eventually.of_forall
  intro t
  by_cases ht : t ∈ Icc 0 L
  · exact mul_le_of_le_one_left (hn t)
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.1) hτ.le))
  · simp [hs t ht]

/-- Corrected KM1.5: positive total delivery is the sole added hold. The
discount factor is everywhere positive, so it preserves the shape's support;
the common discounted integral is therefore positive at every τ>0. -/
theorem discounted_shape_pos {φ : ℝ → ℝ} {L τ : ℝ} (hτ : 0 < τ)
    (hm : Measurable φ) (hn : ∀ t, 0 ≤ φ t)
    (hb : ∃ M : ℝ, ∀ t, φ t ≤ M) (hs : ∀ t, t ∉ Icc 0 L → φ t = 0)
    (hdelivery : 0 < ∫ t, φ t) :
    0 < ∫ t, Real.exp (-t / τ) * φ t := by
  have he : Function.support (fun t ↦ Real.exp (-t / τ) * φ t) = Function.support φ := by
    ext t
    simp [Function.mem_support, Real.exp_ne_zero]
  rw [integral_pos_iff_support_of_nonneg
    (fun t ↦ mul_nonneg (Real.exp_pos _).le (hn t))
    (discounted_shape_integrable hτ hm hn hb hs), he]
  exact (integral_pos_iff_support_of_nonneg hn (short_shape_integrable hm hn hb hs)).mp hdelivery

/-- Translation of KM1.5's actual value onto its common discounted integral.
The nonnegative delay and the original support hold put the shifted shape
in [0,∞); the endpoint has zero Lebesgue measure. Translation invariance and
the exponential addition identity supply the factor, without a shift premise. -/
theorem deliveryValue_eq {φ : ℝ → ℝ} {L τ R d : ℝ} (hd : 0 ≤ d)
    (hs : ∀ t, t ∉ Icc 0 L → φ t = 0) :
    deliveryValue φ τ R d =
      R * Real.exp (-d / τ) * (∫ t, Real.exp (-t / τ) * φ t) := by
  unfold deliveryValue
  rw [← integral_Ici_eq_integral_Ioi]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht ↦ ?_)]
  · calc
      _ = ∫ t, (R * Real.exp (-d / τ)) *
          (Real.exp (-(t - d) / τ) * φ (t - d)) := by
            apply integral_congr_ae
            apply Eventually.of_forall
            intro t
            dsimp only
            have he : -t / τ = -d / τ + -(t - d) / τ := by ring
            rw [he, Real.exp_add]
            ring
      _ = _ := by
        rw [integral_const_mul,
          integral_sub_right_eq_self (fun t : ℝ ↦ Real.exp (-t / τ) * φ t) d]
  · have hzero : φ (t - d) = 0 := hs (t - d) (by
      intro h
      simp only [mem_Ici, not_le] at ht
      linarith [h.1])
    simp [hzero]

/-- The shifted value's integrand is integrable under the original shape
holds and τ>0. Translation of the integrable discounted shape and scalar
multiplication prove this; no value-integrability premise is supplied. -/
theorem delivery_integrable {φ : ℝ → ℝ} {L τ : ℝ} (R d : ℝ) (hτ : 0 < τ)
    (hm : Measurable φ) (hn : ∀ t, 0 ≤ φ t)
    (hb : ∃ M : ℝ, ∀ t, φ t ≤ M) (hs : ∀ t, t ∉ Icc 0 L → φ t = 0) :
    Integrable (fun t ↦ Real.exp (-t / τ) * (R * φ (t - d))) := by
  have hi := ((discounted_shape_integrable hτ hm hn hb hs).comp_sub_right d).const_mul
    (R * Real.exp (-d / τ))
  convert hi using 1
  ext t
  have he : -t / τ = -d / τ + -(t - d) / τ := by ring
  rw [he, Real.exp_add]
  ring

/-- Corrected KM1.5: a positive scale and nonnegative delay give a positive
value from the original shape holds and positive total delivery. -/
theorem deliveryValue_pos {φ : ℝ → ℝ} {L τ R d : ℝ}
    (hτ : 0 < τ) (hR : 0 < R) (hd : 0 ≤ d)
    (hm : Measurable φ) (hn : ∀ t, 0 ≤ φ t)
    (hb : ∃ M : ℝ, ∀ t, φ t ≤ M) (hs : ∀ t, t ∉ Icc 0 L → φ t = 0)
    (hdelivery : 0 < ∫ t, φ t) : 0 < deliveryValue φ τ R d := by
  rw [deliveryValue_eq hd hs]
  exact mul_pos (mul_pos hR (Real.exp_pos _)) (discounted_shape_pos hτ hm hn hb hs hdelivery)

/-- Corrected KM1.5, the ratio. P: shape, window, scales, delays and patience.
E: exactly the stop's positive parameters, nonnegative delays, measurable,
nonnegative, bounded short shape, and the corrected positive total delivery.
The common factor's integrability, positivity and the shift are derived above.
The positive window hold is retained as stated, though the proof also covers
any window for which positive total delivery is possible. -/
theorem shifted_shape_ratio {φ : ℝ → ℝ} {L τ R₀ R₁ d₀ d₁ : ℝ}
    (hτ : 0 < τ) (_hR₀ : 0 < R₀) (_hR₁ : 0 < R₁) (hd₀ : 0 ≤ d₀) (hd₁ : 0 ≤ d₁)
    (_hL : 0 < L) (hm : Measurable φ) (hn : ∀ t, 0 ≤ φ t)
    (hb : ∃ M : ℝ, ∀ t, φ t ≤ M) (hs : ∀ t, t ∉ Icc 0 L → φ t = 0)
    (hdelivery : 0 < ∫ t, φ t) :
    deliveryValue φ τ R₁ d₁ / deliveryValue φ τ R₀ d₀ =
      (R₁ / R₀) * Real.exp (-(d₁ - d₀) / τ) := by
  have hI := (discounted_shape_pos hτ hm hn hb hs hdelivery).ne'
  rw [deliveryValue_eq hd₁ hs, deliveryValue_eq hd₀ hs, mul_div_mul_right _ _ hI]
  rw [mul_div_mul_comm, ← Real.exp_sub]
  congr 2
  ring


/-- Corrected KM1.5, the later-choice threshold in both directions, on the
values themselves. P: the same shape and parameters. E: exactly the ratio's
holds, plus the entry's later delay and larger scale. The positive common
factor and the positive logarithm are derived, not assumed. -/
theorem later_value_iff {φ : ℝ → ℝ} {L τ R₀ R₁ d₀ d₁ : ℝ}
    (hτ : 0 < τ) (hR₀ : 0 < R₀) (hR₁ : 0 < R₁) (hd₀ : 0 ≤ d₀) (hd₁ : 0 ≤ d₁)
    (hL : 0 < L) (hm : Measurable φ) (hn : ∀ t, 0 ≤ φ t)
    (hb : ∃ M : ℝ, ∀ t, φ t ≤ M) (hs : ∀ t, t ∉ Icc 0 L → φ t = 0)
    (hdelivery : 0 < ∫ t, φ t) (_hlater : d₀ < d₁) (hlarger : R₀ < R₁) :
    deliveryValue φ τ R₀ d₀ < deliveryValue φ τ R₁ d₁ ↔
      (d₁ - d₀) / Real.log (R₁ / R₀) < τ := by
  have hV₀ := deliveryValue_pos hτ hR₀ hd₀ hm hn hb hs hdelivery
  have hlog : 0 < Real.log (R₁ / R₀) := Real.log_pos ((one_lt_div hR₀).mpr hlarger)
  rw [← one_lt_div hV₀, shifted_shape_ratio hτ hR₀ hR₁ hd₀ hd₁ hL hm hn hb hs hdelivery]
  rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos _), one_mul,
    ← Real.lt_log_iff_exp_lt (div_pos hR₁ hR₀), div_lt_iff₀ hτ, div_lt_iff₀ hlog]
  rw [mul_comm]


/-- Corrected KM1.5: the ratio of the two actual delivery values is strictly
increasing on all positive patience parameters. P: the same fixed shape,
scales and delays. E: the original shape holds, positive total delivery,
positive scales, nonnegative delays, and a strictly later second delivery.
No ordering of the scales is required; the common factor is positive for
each patience parameter by `discounted_shape_pos`. -/
theorem value_ratio_strictMonoOn {φ : ℝ → ℝ} {L R₀ R₁ d₀ d₁ : ℝ}
    (hR₀ : 0 < R₀) (hR₁ : 0 < R₁) (hd₀ : 0 ≤ d₀) (hd₁ : 0 ≤ d₁)
    (hL : 0 < L) (hm : Measurable φ) (hn : ∀ t, 0 ≤ φ t)
    (hb : ∃ M : ℝ, ∀ t, φ t ≤ M) (hs : ∀ t, t ∉ Icc 0 L → φ t = 0)
    (hdelivery : 0 < ∫ t, φ t) (hlater : d₀ < d₁) :
    StrictMonoOn (fun τ ↦ deliveryValue φ τ R₁ d₁ / deliveryValue φ τ R₀ d₀) (Ioi 0) := by
  intro τ hτ υ hυ hτυ
  dsimp only
  rw [shifted_shape_ratio hτ hR₀ hR₁ hd₀ hd₁ hL hm hn hb hs hdelivery,
    shifted_shape_ratio hυ hR₀ hR₁ hd₀ hd₁ hL hm hn hb hs hdelivery]
  apply mul_lt_mul_of_pos_left _ (div_pos hR₁ hR₀)
  apply Real.exp_lt_exp.mpr
  have hdiv : (d₁ - d₀) / υ < (d₁ - d₀) / τ :=
    (div_lt_div_iff_of_pos_left (sub_pos.mpr hlater) hυ hτ).mpr hτυ
  simpa only [neg_div] using neg_lt_neg hdiv


end
end MindFormal.ReadPatterns
