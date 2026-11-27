import MindFormal.Example.PageReductions.ScalarContrast
set_option linter.style.header false

/-! Scalar subtraction and integration on arbitrary retained-state windows. -/
namespace MindFormal.PageReductions
noncomputable section
open Set MeasureTheory

theorem constant_forcing_solution {w : ℝ → ℝ} {U H : ℝ} (hH : 0 ≤ H)
    (hw : Continuous w)
    (he : ∀ t ∈ Icc 0 H, w t = w 0 + ∫ s in (0 : ℝ)..t, U - w s) :
    w H = U+(w 0-U)*Real.exp (-H) := by
  let v := fun t ↦ U+(w 0-U)*Real.exp (-t)
  have hv : Continuous v := by unfold v; fun_prop
  have hv0 : v 0 = w 0 := by simp [v]
  have hdv (t : ℝ) : HasDerivAt v (U-v t) t := by
    have hh := (((hasDerivAt_id t).neg.exp).const_mul (w 0-U)).const_add U
    convert hh using 1 <;> first | rfl | (dsimp [v]; ring)
  have hh := contrast_integral_solution hH (hw.sub hv) (a := fun _ ↦ -1) continuous_const (by
    intro t ht
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hdv s)
      ((continuous_const.sub hv).intervalIntegrable 0 t)
    have hf : (fun s ↦ (-1 : ℝ) * (w-v) s) = fun s ↦ (U-w s)-(U-v s) := by
      funext s; dsimp; ring
    rw [hf, intervalIntegral.integral_sub (f := fun s ↦ U-w s) (g := fun s ↦ U-v s)
      ((continuous_const.sub hw).intervalIntegrable _ _)
      ((continuous_const.sub hv).intervalIntegrable _ _)]
    dsimp only [Pi.sub_apply] at *
    linarith [he t ht])
  dsimp only [Pi.sub_apply] at hh
  rw [hv0, sub_self, zero_mul] at hh
  exact sub_eq_zero.mp hh

theorem contrast_solution_from {w q : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hw : Continuous w) (hq : Continuous q)
    (he : ∀ t ∈ Icc a b, w t = w a + ∫ s in a..t, q s * w s) :
    w b = w a * Real.exp (∫ s in a..b, q s) := by
  have hh := contrast_integral_solution (sub_nonneg.mpr hab)
    (hw.comp (continuous_id.add continuous_const))
    (hq.comp (continuous_id.add continuous_const)) (w := fun t ↦ w (t+a))
    (a := fun t ↦ q (t+a)) (by
      intro t ht
      rw [intervalIntegral.integral_comp_add_right (fun s ↦ q s*w s) a, zero_add]
      exact he (t+a) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  rw [intervalIntegral.integral_comp_add_right] at hh
  simpa only [sub_add_cancel, zero_add] using hh

theorem contrast_exponent_from {C D : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hC : Continuous C) (hD : Continuous D)
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt C (D t) (Ici a) t) :
    (∫ t in a..b, C t*(D t-C t)) =
      (C b^2-C a^2)/2-∫ t in a..b, C t^2 := by
  have hh := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab
    ((hC.pow 2).div_const 2).continuousOn
    (fun t ht ↦ show HasDerivWithinAt (fun u ↦ C u^2/2) (C t*D t) (Ioi t) t from by
      convert (((hd t ⟨ht.1.le, ht.2.le⟩).pow 2).div_const 2).mono
        (show Ioi t ⊆ Ici a from fun u hu ↦ ht.1.le.trans hu.le) using 1; ring)
    ((hC.mul hD).intervalIntegrable _ _)
  have hf : (fun t ↦ C t*(D t-C t)) = fun t ↦ C t*D t-C t^2 := by funext t; ring
  rw [hf, intervalIntegral.integral_sub (f := fun t ↦ C t*D t) (g := fun t ↦ C t^2)
    ((hC.mul hD).intervalIntegrable _ _) ((hC.pow 2).intervalIntegrable _ _), hh]
  simp only [Pi.pow_apply]
  ring

end
end MindFormal.PageReductions
