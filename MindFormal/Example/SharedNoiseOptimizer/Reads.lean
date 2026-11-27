import MindFormal.Equations.AdmittedMind
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! The scalar native reads in OC18, on their physical domain. -/

namespace MindFormal.SharedNoiseOptimizer
noncomputable section
open Set
open scoped NNReal

/-- 03.19 OC18: the derivative of the specified hyperbolic-tangent output
primitive is derived from the sinh/cosh quotient on all signed values. -/
theorem hasDerivAt_tanh (x : ℝ) :
    HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  rw [show Real.tanh = Real.sinh / Real.cosh by
    ext y
    exact Real.tanh_eq_sinh_div_cosh y]
  simpa only [← sq, Real.cosh_sq_sub_sinh_sq] using h

/-- 03.19 OC18: the bounded score perturbation is strictly increasing in
the scalar signed value, so a persistent positive value gap gives strict scores. -/
theorem tanh_strictMono : StrictMono Real.tanh := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(hasDerivAt_tanh x).deriv]
  positivity

/-- 03.19 OC18: the signed-value perturbation is globally one-Lipschitz.
This supplies primitive admission regularity, rather than an assumed read hold. -/
theorem tanh_lipschitz : LipschitzWith 1 Real.tanh := by
  apply lipschitzWith_of_nnnorm_deriv_le (fun x ↦ (hasDerivAt_tanh x).differentiableAt)
  intro x
  change ‖deriv Real.tanh x‖ ≤ (1 : ℝ)
  rw [(hasDerivAt_tanh x).deriv, Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact (div_le_one (by positivity)).mpr (by nlinarith [Real.one_le_cosh x])

/-- 03.19 OC18: the scalar value read uses the sole value and horizon
coordinate on the physical activity/value state, without any history argument. -/
def scalarValue (z : NativeReadState 1 Unit) : ℝ := z.val.2 0 ()

/-- 03.19 OC18: the sole scalar value evaluation is one-Lipschitz on the
physical read domain. Every coordinate projection uses the inherited norm. -/
theorem scalarValue_lipschitz : LipschitzWith 1 scalarValue := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  change dist (z.val.2 0 ()) (w.val.2 0 ()) ≤ 1 * dist z w
  rw [one_mul]
  have hd : dist z.val.2 w.val.2 ≤ dist z w := by
    change dist z.val.2 w.val.2 ≤ dist z.val w.val
    simpa using LipschitzWith.prod_snd.dist_le_mul z.val w.val
  exact (dist_le_pi_dist (z.val.2 0) (w.val.2 0) ()).trans
    ((dist_le_pi_dist z.val.2 w.val.2 0).trans hd)

/-- 03.19 OC18: the native output read is x+c₀*tanh(v) for signed value
and nonnegative activity; c₀ is a fixed real primitive coefficient. -/
def score (c₀ : ℝ) (z : NativeReadState 1 Unit) : ℝ :=
  z.val.1 + c₀ * Real.tanh (scalarValue z)

/-- 03.19 OC18: the exact native score is globally Lipschitz on its
physical domain for every fixed coefficient, including the admission case c₀>0. -/
theorem score_lipschitz (c₀ : ℝ) : LipschitzWith (1 + ‖c₀‖₊) (score c₀) := by
  have hx : LipschitzWith 1 (fun z : NativeReadState 1 Unit ↦ z.val.1) :=
    LipschitzWith.of_dist_le_mul fun z w ↦ by
      change dist z.val.1 w.val.1 ≤ (1 : ℝ) * dist z.val w.val
      simpa using LipschitzWith.prod_fst.dist_le_mul z.val w.val
  change LipschitzWith (1 + ‖c₀‖₊) (fun z : NativeReadState 1 Unit ↦
    z.val.1 + c₀ * Real.tanh (scalarValue z))
  simpa only [one_mul, mul_one, smul_eq_mul, Function.comp_def] using
    hx.add ((lipschitzWith_smul (β := ℝ) c₀).comp
      (tanh_lipschitz.comp scalarValue_lipschitz))

/-- 03.19 OC18: equal activity and a strict scalar value gap imply strict
output-score superiority for positive c₀. Equality of activities is an explicit
algebraic hold here; deriving it for the actual run is a separate obligation. -/
theorem score_strict {c₀ : ℝ} (hc₀ : 0 < c₀) {z w : NativeReadState 1 Unit}
    (hx : z.val.1 = w.val.1) (hv : scalarValue w < scalarValue z) :
    score c₀ w < score c₀ z := by
  dsimp [score]
  rw [hx]
  linarith [mul_lt_mul_of_pos_left (tanh_strictMono hv) hc₀]

/-- 03.19 OC18: from zero initial activity, every initial score is below
the action threshold when 0<c₀<ω. No immediate or priority-only act is supplied. -/
theorem score_initial_unqualified {c₀ ω : ℝ} (hc₀ : 0 < c₀) (hω : c₀ < ω)
    (v : ℝ) : score c₀ ⟨(0, fun _ _ ↦ v), le_rfl⟩ < ω := by
  change 0 + c₀ * Real.tanh v < ω
  have h := mul_lt_mul_of_pos_left (Real.tanh_lt_one v) hc₀
  linarith

/-- 03.19 OC18: the bounded score is strictly above x-c₀ for every signed
value when c₀>0. This is a pointwise guard estimate; it does not prove that
the native focus remains quiet on a solved trajectory. -/
theorem score_lower {c₀ : ℝ} (hc₀ : 0 < c₀) (z : NativeReadState 1 Unit) :
    z.val.1 - c₀ < score c₀ z := by
  have h := mul_lt_mul_of_pos_left (Real.neg_one_lt_tanh (scalarValue z)) hc₀
  dsimp [score]
  linarith

end
end MindFormal.SharedNoiseOptimizer
