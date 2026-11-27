import MindFormal.Tools.A881MovingReturn.FadingConvolution
import MindFormal.Tools.A881AcquiredRoutes.ReadMargins
import MindFormal.Tools.PairedReflection
set_option linter.style.header false

/-! A nondecreasing target cannot produce a second upward level crossing.
The entire prefix is checked; an instantaneous target crossing is never
substituted for the activity's first contact. -/
namespace MindFormal.A881MovingReturn
noncomputable section
open Set MeasureTheory A881AcquiredRoutes

theorem FixedSupport.target_monotone (F : FixedSupport) : Monotone F.target := by
  intro s t hst
  have he : Real.exp (-F.δ * t) ≤ Real.exp (-F.δ * s) :=
    Real.exp_le_exp.mpr (by nlinarith [F.rate_positive])
  have hp : F.pool t ≤ F.pool s := by
    dsimp [FixedSupport.pool]
    linarith [mul_le_mul_of_nonneg_left he F.load_nonnegative]
  apply max_le_max_right
  exact sub_le_sub_right
    (div_le_div_of_nonneg_left F.support_positive.le (F.pool_positive t) hp) _

theorem FixedSupport.activity_continuous (F : FixedSupport) (ν x : ℝ) :
    Continuous (expConv ν x F.target) :=
  continuous_iff_continuousAt.mpr fun t =>
    (expConv_hasDerivAt_continuous F.target_continuous ν x t).continuousAt

theorem FixedSupport.below_before_target (F : FixedSupport) {ν x α t : ℝ}
    (hν : 0 < ν) (hx : x < α) (ht : 0 ≤ t) (hT : F.target t ≤ α) :
    expConv ν x F.target t < α := by
  have hm := expConv_mono hν ht (le_refl x) (F.target_continuous.intervalIntegrable _ _)
    intervalIntegrable_const (fun s hs => (F.target_monotone hs.2).trans hT)
  rw [constant_convolution hν] at hm
  have hp := mul_lt_mul_of_pos_left hx (Real.exp_pos (-ν * t))
  linarith

theorem FixedSupport.strict_after_root (F : FixedSupport) {ν x α τ t : ℝ}
    (hν : 0 < ν) (hx : x < α) (hτ : 0 ≤ τ)
    (hr : expConv ν x F.target τ = α) (ht : τ < t) : α < expConv ν x F.target t := by
  have ha : α < F.target τ := by
    by_contra! hn
    have hb := F.below_before_target hν hx hτ hn
    rw [hr] at hb
    exact lt_irrefl _ hb
  have hm := expConv_mono hν (sub_nonneg.mpr ht.le) (le_refl α)
    intervalIntegrable_const
    ((F.target_continuous.comp (by fun_prop : Continuous (fun s : ℝ => τ + s))).intervalIntegrable
      0 (t - τ))
    (fun s hs => F.target_monotone (by linarith [hs.1] : τ ≤ τ + s))
  rw [constant_convolution hν] at hm
  have hi := A595Carried.expConv_restart (ν := ν) (x := x) (a := τ) (t := t - τ) F.target
    (F.target_continuous.intervalIntegrable _ _) (F.target_continuous.intervalIntegrable _ _)
  rw [hr, add_sub_cancel] at hi
  dsimp only [Function.comp_def] at hm
  rw [← hi] at hm
  have he : Real.exp (-ν * (t - τ)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  nlinarith

theorem FixedSupport.unique_first_return (F : FixedSupport) {ν x α ε : ℝ}
    (hν : 0 < ν) (hx0 : 0 ≤ x) (hx : x < α) (hα : 0 < α) (hε : 0 < ε)
    (hs : 0 < F.slack (α + 2 * ε)) :
    ∃ τ, 0 < τ ∧ τ ≤ F.horizon ν α ε ∧ expConv ν x F.target τ = α ∧
      (∀ t, 0 ≤ t → t < τ → expConv ν x F.target t < α) ∧
      (∀ t, τ < t → α < expConv ν x F.target t) ∧
      α < F.target τ := by
  have hb := F.return_bound hν hx0 hα hε hs
  have hc : Continuous (fun t => expConv ν x F.target t - α) :=
    (F.activity_continuous ν x).sub continuous_const
  obtain ⟨τ, hτ, hh⟩ := firstContact_by hc ⟨hb.1, le_rfl⟩
    (by linarith [hb.2])
  have hz : (expConv ν x F.target 0 - α) < 0 := by rw [expConv_zero]; linarith
  obtain ⟨hp, hr, hH, hbefore⟩ := firstContact_root hc hz hh
  have hroot : expConv ν x F.target τ = α := sub_eq_zero.mp hr
  refine ⟨τ, hp, hH, hroot, ?_, ?_, ?_⟩
  · intro t ht htt
    have hh := hbefore t ⟨ht, htt.le.trans hH⟩ htt
    linarith
  · intro t ht
    exact F.strict_after_root hν hx hp.le hroot ht
  · by_contra! hn
    have hbad := F.below_before_target hν hx hp.le hn
    rw [hroot] at hbad
    exact lt_irrefl _ hbad

/-- Once the activity has caught its nondecreasing target it stays below
that target. Thus its derivative cannot become negative again. -/
theorem FixedSupport.no_second_valley (F : FixedSupport) {ν x r t : ℝ}
    (hν : 0 < ν) (hx : 0 ≤ x) (hr : 0 ≤ r) (hrt : r ≤ t)
    (hcatch : expConv ν x F.target r ≤ F.target r) :
    expConv ν x F.target t ≤ F.target t ∧
      0 ≤ ν * (F.target t - expConv ν x F.target t) := by
  have hentry := F.activity_nonnegative hν hx hr
  have hm := (expConv_bounds hν (sub_nonneg.mpr hrt) hentry
    ((F.target_continuous.comp (by fun_prop : Continuous (fun s : ℝ => r + s))).intervalIntegrable
      0 (t - r))
    (fun s _ => le_max_right _ _)
    (fun s hs => F.target_monotone (by linarith [hs.2] : r + s ≤ t))).2
  have hmax : max (expConv ν x F.target r) (F.target t) = F.target t :=
    max_eq_right (hcatch.trans (F.target_monotone hrt))
  have hi := A595Carried.expConv_restart (ν := ν) (x := x) (a := r) (t := t - r) F.target
    (F.target_continuous.intervalIntegrable _ _) (F.target_continuous.intervalIntegrable _ _)
  dsimp only [Function.comp_def] at hm
  rw [add_sub_cancel] at hi
  rw [← hi, hmax] at hm
  exact ⟨hm, mul_nonneg hν.le (sub_nonneg.mpr hm)⟩

end
end MindFormal.A881MovingReturn
