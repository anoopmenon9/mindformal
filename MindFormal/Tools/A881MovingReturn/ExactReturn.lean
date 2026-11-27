import MindFormal.Tools.A881MovingReturn.FadingPrimitive
import MindFormal.Tools.A881MovingReturn.FirstReturn
set_option linter.style.header false

/-! Exact R10/R11 formulas retain the entering activity, clipping time,
and the complete self-including pool. -/
namespace MindFormal.A881MovingReturn
noncomputable section
open Set MeasureTheory A881AcquiredRoutes

theorem load_at_log_time {δ D s : ℝ} (hδ : 0 < δ) (hD : 0 < D) (hs : 0 < s) :
    D * Real.exp (-δ * (Real.log (D / s) / δ)) = s := by
  have he : -δ * (Real.log (D / s) / δ) = -Real.log (D / s) := by field_simp
  rw [he, Real.exp_neg, Real.exp_log (div_pos hD hs)]
  field_simp

theorem load_before_log_time {δ D s t : ℝ} (hδ : 0 < δ) (hD : 0 < D) (hs : 0 < s)
    (ht : t ≤ Real.log (D / s) / δ) : s ≤ D * Real.exp (-δ * t) := by
  rw [← load_at_log_time hδ hD hs]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hD.le

theorem FixedSupport.target_at_star (F : FixedSupport) {α : ℝ} (hα : 0 < α)
    (hs : 0 < F.slack α) (hD : 0 < F.D) :
    F.target (Real.log (F.D / F.slack α) / F.δ) = α := by
  have hg : 0 < F.g + α := add_pos_of_nonneg_of_pos F.inhibition_nonnegative hα
  have hp : F.pool (Real.log (F.D / F.slack α) / F.δ) = F.z / (F.g + α) := by
    unfold FixedSupport.pool
    rw [load_at_log_time F.rate_positive hD hs]
    unfold FixedSupport.slack
    ring
  unfold FixedSupport.target
  rw [hp]
  have hq : F.z / (F.z / (F.g + α)) - F.g = α := by
    field_simp [F.support_positive.ne']
    ring
  rw [hq, max_eq_left hα.le]

theorem FixedSupport.clipping_before (F : FixedSupport) (hg : 0 < F.g)
    (hs : 0 < F.slack 0) {t : ℝ} (ht : t ≤ Real.log (F.D / F.slack 0) / F.δ)
    (hD : 0 < F.D) : F.target t = 0 := by
  have hl := load_before_log_time F.rate_positive hD hs ht
  have hp : F.z / F.g ≤ F.pool t := by
    dsimp [FixedSupport.pool, FixedSupport.slack] at *
    simp only [add_zero] at *
    linarith
  have hq : F.z / F.pool t ≤ F.g :=
    (div_le_iff₀ (F.pool_positive t)).mpr ((div_le_iff₀ hg).mp hp |>.trans_eq (mul_comm _ _))
  exact max_eq_right (sub_nonpos.mpr hq)

theorem FixedSupport.clipping_after (F : FixedSupport) (hg : 0 < F.g)
    (hs : 0 < F.slack 0) {t : ℝ} (ht : switchTime F.δ F.D (F.slack 0) ≤ t) :
    F.target t = F.z / F.pool t - F.g := by
  have hl := load_after_switch F.rate_positive F.load_nonnegative hs ht
  have hp : F.pool t ≤ F.z / F.g := by
    dsimp [FixedSupport.pool, FixedSupport.slack] at *
    simp only [add_zero] at *
    linarith
  have hq : F.g ≤ F.z / F.pool t := (le_div_iff₀ (F.pool_positive t)).mpr
    (by simpa only [mul_comm] using (le_div_iff₀ hg).mp hp)
  exact max_eq_left (sub_nonneg.mpr hq)

theorem FixedSupport.clipped_prefix (F : FixedSupport) (hg : 0 < F.g)
    (hs : 0 < F.slack 0) (hD : 0 < F.D) (ν x : ℝ) {t : ℝ}
    (ht : 0 ≤ t) (htg : t ≤ switchTime F.δ F.D (F.slack 0)) :
    expConv ν x F.target t = x * Real.exp (-ν * t) := by
  by_cases ht0 : t = 0
  · simp [ht0, expConv_zero]
  have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  have hlog : switchTime F.δ F.D (F.slack 0) = Real.log (F.D / F.slack 0) / F.δ :=
    max_eq_right (by
      dsimp [switchTime] at htg
      rcases (max_cases (0 : ℝ) (Real.log (F.D / F.slack 0) / F.δ)) with h | h
      · linarith [h.1]
      · exact h.2.le)
  have hi : (∫ s in (0 : ℝ)..t, Real.exp (ν * s) * F.target s) = 0 := by
    calc
      _ = ∫ s in (0 : ℝ)..t, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro s hs'
        rw [uIcc_of_le ht] at hs'
        dsimp only
        rw [F.clipping_before hg hs ((hs'.2.trans htg).trans_eq hlog) hD, mul_zero]
      _ = 0 := by simp
  simp [expConv, hi, mul_comm]

def FixedSupport.J (F : FixedSupport) (ν t : ℝ) : ℝ :=
  fadingPrimitive F.δ F.D F.base (ν / F.δ) (Real.exp (F.δ * t))

theorem FixedSupport.J_gauss (F : FixedSupport) {ν : ℝ} (hν : 0 < ν) (hD : 0 < F.D)
    (t : ℝ) : F.J ν t =
      (Real.exp (F.δ * t)) ^ (ν / F.δ + 1) / (F.δ * F.D * (ν / F.δ + 1)) *
        gaussEuler (ν / F.δ + 1) (-F.base * Real.exp (F.δ * t) / F.D) :=
  fadingPrimitive_gauss F.rate_positive hD F.base_positive
    (div_pos hν F.rate_positive) (Real.exp_pos _)

theorem FixedSupport.fading_formula (F : FixedSupport) {ν : ℝ} (hν : 0 < ν)
    (hg : 0 < F.g) (hs : 0 < F.slack 0) (hD : 0 < F.D) (x : ℝ) {t : ℝ}
    (ht : switchTime F.δ F.D (F.slack 0) ≤ t) :
    expConv ν x F.target t = Real.exp (-ν * t) *
      (x + ν * F.z * (F.J ν t - F.J ν (switchTime F.δ F.D (F.slack 0))) -
        F.g * (Real.exp (ν * t) - Real.exp (ν * switchTime F.δ F.D (F.slack 0)))) := by
  let b := switchTime F.δ F.D (F.slack 0)
  let f := fun s : ℝ => Real.exp (ν * s) * F.target s
  have hb : 0 ≤ b := switchTime_nonnegative _ _ _
  have hf : Continuous f := (by fun_prop : Continuous (fun s : ℝ => Real.exp (ν * s))).mul
    F.target_continuous
  have hp : ∫ s in (0 : ℝ)..b, f s = 0 := by
    have hh := F.clipped_prefix hg hs hD ν x hb le_rfl
    unfold expConv at hh
    have hn := Real.exp_ne_zero (-ν * b)
    have he : Real.exp (-ν * b) * (ν * ∫ s in (0 : ℝ)..b, f s) = 0 := by
      dsimp [f]; nlinarith [hh]
    exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hn)).resolve_left hν.ne'
  have hd (s : ℝ) (hs' : s ∈ uIcc b t) :
      HasDerivAt (fun s => F.z * F.J ν s - F.g / ν * Real.exp (ν * s)) (f s) s := by
    rw [uIcc_of_le ht] at hs'
    have hJ := (fadingPrimitive_derivative F hν hD s).const_mul F.z
    have he := (((hasDerivAt_id s).const_mul ν).exp).const_mul (F.g / ν)
    have hh := hJ.sub he
    apply hh.congr_deriv
    dsimp only [f, id_eq]
    rw [F.clipping_after hg hs hs'.1]
    field_simp
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hf.intervalIntegrable b t)
  have hsplit : (∫ s in (0 : ℝ)..b, f s) + (∫ s in b..t, f s) = ∫ s in (0 : ℝ)..t, f s :=
    intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable 0 b) (hf.intervalIntegrable b t)
  rw [hp, zero_add, hi] at hsplit
  unfold expConv
  change Real.exp (-ν * t) * (x + ν * ∫ s in (0 : ℝ)..t, f s) = _
  rw [← hsplit]
  field_simp
  ring

theorem FixedSupport.zero_load (F : FixedSupport) {ν : ℝ} (hν : 0 < ν)
    (hD : F.D = 0) (x t : ℝ) :
    expConv ν x F.target t = Real.exp (-ν * t) * x +
      max (F.z / F.base - F.g) 0 * (1 - Real.exp (-ν * t)) := by
  have he : F.target = fun _ => max (F.z / F.base - F.g) 0 := by
    funext s
    simp [FixedSupport.target, FixedSupport.pool, hD]
  rw [he, constant_convolution hν]

end
end MindFormal.A881MovingReturn
