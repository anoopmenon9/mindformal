import MindFormal.Equations.FirstCrossing
set_option linter.style.header false

namespace MindFormal
noncomputable section

/-- 04.26: reference value with one traced presence, linear value response,
zero external reward and no other value contributor. E is accumulated squared presence. -/
def wearValue (η τ initialPresence initialValue : ℝ) (C E : ℝ → ℝ) (t : ℝ) : ℝ :=
  initialValue * Real.exp (η / 2 * ((C t) ^ 2 - initialPresence ^ 2) - η / τ * E t)

/-- 04.26.
At any time where presence has the supplied derivative and accumulated exposure has derivative
equal to squared presence, the displayed exponential value curve has the scalar III derivative
shown in the signature. This is the pointwise reference identity in 04.26; a whole solution
requires these derivative premises throughout the interval. -/
theorem wearValue_solves (η τ C₀ v₀ : ℝ) (C E : ℝ → ℝ) (t dC : ℝ)
    (hC : HasDerivAt C dC t) (hE : HasDerivAt E ((C t) ^ 2) t) :
    HasDerivAt (wearValue η τ C₀ v₀ C E)
      (η * (C t * dC - (C t) ^ 2 / τ) * wearValue η τ C₀ v₀ C E t) t := by
  convert ((((hC.pow 2).sub_const (C₀ ^ 2)).const_mul (η / 2)).sub
    (hE.const_mul (η / τ))).exp.const_mul v₀ using 1
  · rfl
  · dsimp [wearValue]
    ring

/-- 04.26.
For a positive trace-decay rate and positive required exposure strictly below the limiting
exponential-tail exposure, the reference accumulated exposure meets the requirement exactly
when elapsed time is at least the displayed logarithmic clock. Equality at that clock is
included, and this is an exposure test rather than a native release time. -/
theorem exposure_clock {rate C₀ Q t : ℝ} (hr : 0 < rate)
    (hQ : 0 < Q) (hreach : Q < C₀ ^ 2 / (2 * rate)) :
    Q ≤ C₀ ^ 2 / (2 * rate) * (1 - Real.exp (-(2 * rate) * t)) ↔
      passageTime (2 * rate) (C₀ ^ 2 / (2 * rate)) 0 Q ≤ t := by
  convert qualification_iff (by linarith : 0 < 2 * rate) hQ hreach using 2
  dsimp [referenceActivity]
  ring

/-- 04.33 TC5: after the displayed bad-duration threshold, positive exponential
growth overcomes the required link and all charged losses. The max with one
handles an already adequate base; strict elapsed time gives a strict margin. -/
theorem bad_duration {base χ Γ need loss t : ℝ} (hχ : 0 < χ) (hΓ : 0 < Γ)
    (ht : Real.log (max 1 ((need + loss - base) / χ)) / Γ < t) :
    need < base + χ * Real.exp (Γ * t) - loss := by
  have hm : 0 < max 1 ((need + loss - base) / χ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have he : max 1 ((need + loss - base) / χ) < Real.exp (Γ * t) := by
    rw [← Real.exp_log hm]
    apply Real.exp_lt_exp.mpr
    have := (div_lt_iff₀ hΓ).1 ht
    linarith
  have hratio := lt_of_le_of_lt (le_max_right 1 ((need + loss - base) / χ)) he
  have := (div_lt_iff₀ hχ).1 hratio
  nlinarith

/-- 04.33: a growth lower bound and a later retention-loss bound imply the
test-time useful link once the bad-duration inequality is strict. The native
choice still requires full-pool and search margins, not just this link threshold. -/
theorem bad_duration_link {base χ Γ need loss t trained retained : ℝ}
    (hχ : 0 < χ) (hΓ : 0 < Γ)
    (ht : Real.log (max 1 ((need + loss - base) / χ)) / Γ < t)
    (hg : base + χ * Real.exp (Γ * t) ≤ trained) (hr : trained - loss ≤ retained) :
    need < retained := by
  have := bad_duration hχ hΓ ht
  linarith

/-- 05.21: the two-exponential trace formula solves D4 during reference activity
decay when trace and activity rates differ. It retains the initial trace tail;
this formula alone does not guarantee useful or positive structure writing. -/
theorem fading_trace_solves {rate ν : ℝ} (hr : rate ≠ ν) (r₀ x₀ t : ℝ) :
    HasDerivAt (fun s ↦ r₀ * Real.exp (-rate * s) +
      rate * x₀ * (Real.exp (-ν * s) - Real.exp (-rate * s)) / (rate - ν))
    (rate * (x₀ * Real.exp (-ν * t) -
      (r₀ * Real.exp (-rate * t) +
        rate * x₀ * (Real.exp (-ν * t) - Real.exp (-rate * t)) / (rate - ν)))) t := by
  have hd : rate - ν ≠ 0 := sub_ne_zero.mpr hr
  have hfirst := (((hasDerivAt_id t).const_mul (-rate)).exp).const_mul r₀
  have hsecond := (((((hasDerivAt_id t).const_mul (-ν)).exp).sub
    (((hasDerivAt_id t).const_mul (-rate)).exp)).const_mul (rate * x₀)).div_const (rate - ν)
  convert hfirst.add hsecond using 1
  · rfl
  · dsimp only [id_eq]
    field_simp
    ring

end
end MindFormal
