import MindFormal.Tools.ActivityConvolution
import Mathlib.Analysis.Calculus.Deriv.Slope
set_option linter.style.header false

namespace MindFormal.A881MovingReturn
noncomputable section
open Filter Set MeasureTheory Topology
open scoped NNReal

theorem lipschitz_derivative_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    {e : ℝ → E} {e' : E} {r' t : ℝ} (he : HasDerivAt e e' t)
    (hr : HasDerivAt (f ∘ e) r' t) : |r'| ≤ K * ‖e'‖ := by
  apply le_of_tendsto_of_tendsto hr.tendsto_slope.norm
    (tendsto_const_nhds.mul he.tendsto_slope.norm)
  apply Eventually.of_forall
  intro s
  simp only [slope_def_module, norm_smul, Real.norm_eq_abs, Function.comp_apply]
  have hh := hf.dist_le_mul (e s) (e t)
  rw [Real.dist_eq, dist_eq_norm] at hh
  exact (mul_le_mul_of_nonneg_left hh (abs_nonneg _)).trans_eq (by ring)

/-- An absolutely continuous moving reference is its own convolution
with target r+r'/ν. This identity retains its entering state and the
derivative term through every branch change. -/
theorem ac_reference_convolution {r : ℝ → ℝ} {ν H : ℝ} (hν : 0 < ν)
    (hr : AbsolutelyContinuousOnInterval r 0 H) :
    r H = expConv ν (r 0) (fun t => r t + deriv r t / ν) H := by
  let E := fun t : ℝ => Real.exp (ν * t)
  have hE : AbsolutelyContinuousOnInterval E 0 H :=
    (by fun_prop : ContDiff ℝ 1 E).contDiffOn.absolutelyContinuousOnInterval
  have hd : ∀ t, deriv E t = ν * E t := by
    intro t
    simpa only [E, id_eq, mul_one, mul_comm] using (((hasDerivAt_id t).const_mul ν).exp).deriv
  have hi := hE.integral_deriv_mul_eq_sub hr
  have hsplit : (∫ t in (0 : ℝ)..H, deriv E t * r t + E t * deriv r t) =
      ν * ∫ t in (0 : ℝ)..H, E t * (r t + deriv r t / ν) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [hd]
    field_simp
  rw [hsplit] at hi
  unfold expConv
  change r H = Real.exp (-ν * H) * (r 0 + ν * ∫ t in (0 : ℝ)..H,
    E t * (r t + deriv r t / ν))
  rw [hi]
  have hcancel : Real.exp (-ν * H) * E H = 1 := by
    dsimp [E]; rw [← Real.exp_add]; ring_nf; simp
  dsimp [E] at *
  simp only [mul_zero, Real.exp_zero, one_mul] at *
  linear_combination -r H * hcancel

end
end MindFormal.A881MovingReturn
