import MindFormal.Tools.ScalarExit.Tilt
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.ScalarExit
noncomputable section
open Set MeasureTheory

/-- OC1.10's endpoint derivative, before cancellation into normalized moments. -/
theorem accuracy_derivative_L (K d : ℝ) {L : ℝ} (hL : 0 < L) :
    HasDerivAt (accuracy K d)
      ((Real.exp (K*(L^2+2*d*L))*mass K (-d) L-
        mass K d L*Real.exp (K*(L^2-2*d*L))) /
        (mass K d L+mass K (-d) L)^2) L := by
  have hp := mass_derivative_L K d L
  have hm := mass_derivative_L K (-d) L
  convert hp.div (hp.add hm) (ne_of_gt (add_pos (mass_pos K d hL) (mass_pos K (-d) hL))) using 1 <;>
    (try dsimp [accuracy]) <;> (first | rfl | congr 1; ring)

/-- The endpoint likelihood ratio strictly exceeds its weighted average. -/
theorem endpoint_ratio_strict {K d L : ℝ} (hK : 0 < K) (hd : 0 < d) (hL : 0 < L) :
    mass K d L*Real.exp (K*(L^2-2*d*L)) <
      Real.exp (K*(L^2+2*d*L))*mass K (-d) L := by
  have hle (z : ℝ) (hz : z ≤ L) :
      Real.exp (K*(z^2+2*d*z))*Real.exp (K*(L^2-2*d*L)) ≤
      Real.exp (K*(L^2+2*d*L))*Real.exp (K*(z^2+2*(-d)*z)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (mul_pos hK hd).le (sub_nonneg.mpr hz)]
  have hlt : Real.exp (K*((0:ℝ)^2+2*d*0))*Real.exp (K*(L^2-2*d*L)) <
      Real.exp (K*(L^2+2*d*L))*Real.exp (K*((0:ℝ)^2+2*(-d)*0)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_lt_exp.mpr
    nlinarith [mul_pos (mul_pos hK hd) hL]
  have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hL
    (show ContinuousOn (fun z : ℝ ↦ Real.exp (K*(z^2+2*d*z))*Real.exp (K*(L^2-2*d*L))) (Icc 0 L) by fun_prop)
    (show ContinuousOn (fun z : ℝ ↦ Real.exp (K*(L^2+2*d*L))*Real.exp (K*(z^2+2*(-d)*z))) (Icc 0 L) by fun_prop)
    (fun z hz ↦ hle z hz.2) ⟨0, ⟨le_rfl,hL.le⟩, hlt⟩
  simpa only [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const, mass] using h

theorem accuracy_derivative_L_pos {K d L : ℝ} (hK : 0 < K) (hd : 0 < d) (hL : 0 < L) :
    0 < deriv (accuracy K d) L := by
  rw [(accuracy_derivative_L K d hL).deriv]
  exact div_pos (sub_pos.mpr (endpoint_ratio_strict hK hd hL))
    (sq_pos_of_pos (add_pos (mass_pos K d hL) (mass_pos K (-d) hL)))

/-- The threshold changes confidence and accuracy through the same lead,
with opposite signs in their difference. -/
theorem gap_derivative_bar (K d S a : ℝ) (hL : 0 < 2*a-S) (F : ℝ → ℝ)
    (hF : DifferentiableAt ℝ F (2*a-S)) :
    HasDerivAt (fun b ↦ F (2*b-S)-accuracy K d (2*b-S))
      (2*(deriv F (2*a-S)-deriv (accuracy K d) (2*a-S))) a := by
  have hA := (accuracy_derivative_L K d hL).differentiableAt.hasDerivAt
  have hg : HasDerivAt (fun b : ℝ ↦ 2*b-S) 2 a := by
    simpa using ((hasDerivAt_id a).const_mul 2).sub_const S
  convert (hF.hasDerivAt.sub hA).comp a hg using 1 <;>
    (try dsimp [Function.comp_def]) ; (first | rfl | rw [hA.deriv]; ring)

/-- At a scale corner the finite difference retains the two competing terms. -/
theorem gap_difference (K d a b : ℝ) (F : ℝ → ℝ) :
    (F b-accuracy K d b)-(F a-accuracy K d a) =
      (F b-F a)-(accuracy K d b-accuracy K d a) := by ring

/-- Differentiating K=nu/(4 upsilon^2) gives the strict positive-noise sign. -/
theorem gap_derivative_noise {ν υ d L : ℝ} (hν : 0 < ν) (hυ : 0 < υ)
    (hd : 0 < d) (hL : 0 < L) (q : ℝ) :
    0 < deriv (fun v ↦ q-accuracy (ν/(4*v^2)) d L) υ := by
  have hK : 0 < ν/(4*υ^2) := by positivity
  have hk : HasDerivAt (fun v : ℝ ↦ ν/(4*v^2)) (-ν/(2*υ^3)) υ := by
    convert (hasDerivAt_const υ ν).div (((hasDerivAt_id υ).pow 2).const_mul 4)
      (by positivity : 4*υ^2 ≠ 0) using 1 <;> (try dsimp [id]) <;>
      (first | rfl | field_simp; ring)
  have hp := (accuracy_derivative_K (ν/(4*υ^2)) d hL).differentiableAt.hasDerivAt
  have he : HasDerivAt (fun v ↦ q-accuracy (ν/(4*v^2)) d L)
      (0-deriv (fun k ↦ accuracy k d L) (ν/(4*υ^2)) * (-ν/(2*υ^3))) υ := by
    convert (hasDerivAt_const υ q).sub (hp.comp υ hk) using 1
    rfl
  rw [he.deriv]
  have hpos := accuracy_derivative_K_pos hK hd hL
  have hn : -ν/(2*υ^3) < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hν) (by positivity)
  nlinarith [mul_neg_of_pos_of_neg hpos hn]

end
end MindFormal.ScalarExit
