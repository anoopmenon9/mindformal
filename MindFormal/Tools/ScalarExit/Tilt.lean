import MindFormal.Tools.ScalarExit.Derivatives
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.ScalarExit
noncomputable section
open Set MeasureTheory

/-- The symmetrized covariance identity on a compact interval. -/
theorem cross_integral (f g w : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hw : Continuous w) (L : ℝ) :
    (∫ z in (0:ℝ)..L, ∫ y in (0:ℝ)..L,
      (w z-w y)*(f z*g y-f y*g z)) =
      2*((∫ z in (0:ℝ)..L, w z*f z)*(∫ z in (0:ℝ)..L, g z)-
        (∫ z in (0:ℝ)..L, f z)*(∫ z in (0:ℝ)..L, w z*g z)) := by
  have hi (z : ℝ) : (∫ y in (0:ℝ)..L, (w z-w y)*(f z*g y-f y*g z)) =
      (w z*f z)*(∫ y in (0:ℝ)..L, g y) - f z*(∫ y in (0:ℝ)..L, w y*g y) -
      (w z*g z)*(∫ y in (0:ℝ)..L, f y) + g z*(∫ y in (0:ℝ)..L, w y*f y) := by
    calc
      _ = ∫ y in (0:ℝ)..L, ((w z*f z)*g y-f z*(w y*g y)-
          (w z*g z)*f y+g z*(w y*f y)) := by
        apply intervalIntegral.integral_congr; intro y _; ring
      _ = _ := by
        rw [intervalIntegral.integral_add, intervalIntegral.integral_sub,
          intervalIntegral.integral_sub]
        · simp only [intervalIntegral.integral_const_mul]
        all_goals apply Continuous.intervalIntegrable; fun_prop
  simp_rw [hi]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_sub,
    intervalIntegral.integral_sub]
  · simp only [intervalIntegral.integral_mul_const]; ring
  all_goals apply Continuous.intervalIntegrable; fun_prop

/-- Strict likelihood-ratio ordering raises the quadratic moment. This is
OC1.9's product-density argument; its strict inequality is proved by integration. -/
theorem quadratic_moment_order {K d L : ℝ} (hK : 0 < K) (hd : 0 < d) (hL : 0 < L) :
    moment 2 K (-d) L * mass K d L < moment 2 K d L * mass K (-d) L := by
  let f := fun z : ℝ ↦ Real.exp (K*(z^2+2*d*z))
  let g := fun z : ℝ ↦ Real.exp (K*(z^2+2*(-d)*z))
  let H := fun z y : ℝ ↦ (z^2-y^2)*(f z*g y-f y*g z)
  have hf : Continuous f := by fun_prop
  have hg : Continuous g := by fun_prop
  have cross {z y : ℝ} (hyz : y < z) : f y*g z < f z*g y := by
    dsimp [f,g]
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_lt_exp.mpr
    nlinarith [mul_pos (mul_pos hK hd) (sub_pos.mpr hyz)]
  have hn (z y : ℝ) (hz : 0 ≤ z) (hy : 0 ≤ y) : 0 ≤ H z y := by
    rcases lt_trichotomy y z with hyz | he | hzy
    · exact mul_nonneg (by nlinarith) (sub_nonneg.mpr (cross hyz).le)
    · simp [H,he]
    · exact mul_nonneg_of_nonpos_of_nonpos (by nlinarith) (sub_nonpos.mpr (cross hzy).le)
  have hpos : 0 < ∫ z in (0:ℝ)..L, ∫ y in (0:ℝ)..L, H z y := by
    apply intervalIntegral.integral_pos hL
    · apply Continuous.continuousOn
      simp_rw [intervalIntegral.integral_of_le hL.le, ← integral_Icc_eq_integral_Ioc]
      exact continuous_parametric_integral_of_continuous (by fun_prop) isCompact_Icc
    · intro z hz
      exact intervalIntegral.integral_nonneg hL.le (fun y hy ↦ hn z y hz.1.le hy.1)
    · refine ⟨L, ⟨hL.le,le_rfl⟩, ?_⟩
      apply intervalIntegral.integral_pos hL (by fun_prop)
      · intro y hy; exact hn L y hL.le hy.1.le
      · refine ⟨0, ⟨le_rfl,hL.le⟩, ?_⟩
        exact mul_pos (by nlinarith) (sub_pos.mpr (cross hL))
  have he := cross_integral f g (fun z ↦ z^2) hf hg (by fun_prop) L
  change (∫ z in (0:ℝ)..L, ∫ y in (0:ℝ)..L, H z y) =
    2*(moment 2 K d L*mass K (-d) L - mass K d L*moment 2 K (-d) L) at he
  nlinarith

/-- The noise-scale derivative includes both the quadratic tilt and the signed
first moments; neither term is discarded. -/
theorem accuracy_derivative_K (K d : ℝ) {L : ℝ} (hL : 0 < L) :
    HasDerivAt (fun q ↦ accuracy q d L)
      (((moment 2 K d L+2*d*moment 1 K d L)*mass K (-d) L-
        mass K d L*(moment 2 K (-d) L-2*d*moment 1 K (-d) L)) /
        (mass K d L+mass K (-d) L)^2) K := by
  have hp := mass_derivative_K K d L
  have hm := mass_derivative_K K (-d) L
  convert hp.div (hp.add hm) (ne_of_gt (add_pos (mass_pos K d hL) (mass_pos K (-d) hL))) using 1 <;>
    (try dsimp [accuracy]) <;> (first | rfl | ring)

theorem accuracy_derivative_K_pos {K d L : ℝ} (hK : 0 < K) (hd : 0 < d) (hL : 0 < L) :
    0 < deriv (fun q ↦ accuracy q d L) K := by
  rw [(accuracy_derivative_K K d hL).deriv]
  apply div_pos _ (sq_pos_of_pos (add_pos (mass_pos K d hL) (mass_pos K (-d) hL)))
  have h := quadratic_moment_order hK hd hL
  have hp := mul_pos (moment_one_pos K d hL) (mass_pos K (-d) hL)
  have hm := mul_pos (mass_pos K d hL) (moment_one_pos K (-d) hL)
  nlinarith [mul_pos hd hp, mul_pos hd hm]

end
end MindFormal.ScalarExit
