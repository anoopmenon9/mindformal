import MindFormal.Tools.A881MovingReturn.ReturnShape
set_option linter.style.header false

namespace MindFormal.A881MovingReturn
noncomputable section
open Set

structure FixedComparison (F : FixedSupport) (ν x α : ℝ) : Prop where
  target_time : 0 < F.slack α → 0 < F.D →
    F.target (Real.log (F.D / F.slack α) / F.δ) = α
  never_reaches : F.slack α ≤ 0 → ∀ t, 0 ≤ t → expConv ν x F.target t < α
  already_targeted : F.D ≤ F.slack α → α ≤ F.target 0
  zero_load : F.D = 0 → ∀ t, expConv ν x F.target t =
    Real.exp (-ν * t) * x + max (F.z / F.base - F.g) 0 * (1 - Real.exp (-ν * t))
  gauss_branch : 0 < F.D → ∀ t, F.J ν t =
    (Real.exp (F.δ * t)) ^ (ν / F.δ + 1) / (F.δ * F.D * (ν / F.δ + 1)) *
      gaussEuler (ν / F.δ + 1) (-F.base * Real.exp (F.δ * t) / F.D)
  clipped_prefix : 0 < F.slack 0 → 0 < F.D → ∀ t, 0 ≤ t →
    t ≤ switchTime F.δ F.D (F.slack 0) → expConv ν x F.target t = x * Real.exp (-ν * t)
  convolution : 0 < F.slack 0 → 0 < F.D → ∀ t,
    switchTime F.δ F.D (F.slack 0) ≤ t →
    expConv ν x F.target t = Real.exp (-ν * t) *
      (x + ν * F.z * (F.J ν t - F.J ν (switchTime F.δ F.D (F.slack 0))) -
        F.g * (Real.exp (ν * t) - Real.exp (ν * switchTime F.δ F.D (F.slack 0))))
  unique_return : 0 < F.slack α → ∃ τ r, 0 ≤ r ∧ r < τ ∧ 0 < τ ∧
    expConv ν x F.target τ = α ∧
    (∀ t, 0 ≤ t → t < τ → expConv ν x F.target t < α) ∧
    (∀ t, τ < t → α < expConv ν x F.target t) ∧
    (F.slack α < F.D → Real.log (F.D / F.slack α) / F.δ < τ) ∧
    (∀ t ∈ Ico 0 r, ν * (F.target t - expConv ν x F.target t) ≤ 0) ∧
    (∀ t, r ≤ t → 0 ≤ ν * (F.target t - expConv ν x F.target t))

/-- R10 and R11, including all ν>0 without excluding resonance. The
nonpositive limiting slack and initially undisplaced cases are explicit. -/
theorem fixed_comparison (F : FixedSupport) {ν x α : ℝ} (hν : 0 < ν)
    (hg : 0 < F.g) (hx0 : 0 ≤ x) (hx : x < α) (hα : 0 < α) :
    FixedComparison F ν x α := by
  refine ⟨F.target_at_star hα, ?_, ?_, fun hD => F.zero_load hν hD x,
    F.J_gauss hν, fun hs hD _ ht htg => F.clipped_prefix hg hs hD ν x ht htg,
    fun hs hD _ ht => F.fading_formula hν hg hs hD x ht, ?_⟩
  · intro hs t ht
    apply F.below_before_target hν hx ht
    apply (F.target_le_iff hα).mpr
    exact hs.trans (mul_nonneg F.load_nonnegative (Real.exp_pos _).le)
  · intro hD
    by_contra! hn
    have hh := (F.target_lt_iff hα).mp hn
    simp only [mul_zero, Real.exp_zero, mul_one] at hh
    linarith
  · intro hs
    obtain ⟨ε, hε, hsε⟩ := F.limit_clearance hα hs
    obtain ⟨τ, hτ, _, hr, hbefore, hafter, hT⟩ :=
      F.unique_first_return hν hx0 hx hα hε hsε
    obtain ⟨r, hr0, hrt, hneg, hpos⟩ := F.valley_before_root hν hx0 hτ hr hT
    refine ⟨τ, r, hr0, hrt, hτ, hr, hbefore, hafter, ?_, hneg, hpos⟩
    intro hD
    have hDp : 0 < F.D := hs.trans hD
    have hstar0 : 0 < Real.log (F.D / F.slack α) / F.δ :=
      div_pos (Real.log_pos ((one_lt_div hs).mpr hD)) F.rate_positive
    have hb := F.below_before_target hν hx hstar0.le (F.target_at_star hα hs hDp).le
    by_contra! hn
    rcases eq_or_lt_of_le hn with he | hlt
    · rw [← he, hr] at hb
      exact lt_irrefl _ hb
    · exact lt_asymm hb (hafter _ hlt)

end
end MindFormal.A881MovingReturn
