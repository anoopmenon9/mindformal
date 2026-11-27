import Mathlib
set_option linter.style.header false

/-! Scalar bounds and regularity for the page's rational saturation and tanh reads. -/
namespace MindFormal.Saturation
noncomputable section
open Set
open scoped NNReal

/-- The rational saturation on its physical nonnegative argument domain. -/
def ratio (x : ℝ) : ℝ := x / (1 + x)

/-- On nonnegative arguments the saturation lies between zero and one. -/
theorem ratio_bounds {x : ℝ} (hx : 0 ≤ x) : 0 ≤ ratio x ∧ ratio x < 1 := by
  unfold ratio
  exact ⟨div_nonneg hx (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

/-- Its derivative is computed from the displayed quotient, including at zero. -/
theorem ratio_deriv {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt ratio (1 / (1 + x) ^ 2) x := by
  have h := (hasDerivAt_id x).div ((hasDerivAt_id x).const_add 1)
    (show 1 + x ≠ 0 by linarith)
  convert h using 1
  · rfl
  · simp

/-- The saturation is strictly increasing throughout its nonnegative domain. -/
theorem ratio_strictMono : StrictMonoOn ratio (Ici 0) := by
  intro x hx y hy hxy
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  unfold ratio
  rw [div_lt_div_iff₀ (by linarith : 0 < 1 + x) (by linarith : 0 < 1 + y)]
  nlinarith

/-- The physical rational saturation is one-Lipschitz, uniformly in its argument. -/
theorem ratio_lipschitz : LipschitzOnWith 1 ratio (Ici 0) := by
  apply (convex_Ici (0 : ℝ)).lipschitzOnWith_of_nnnorm_deriv_le
    (fun x hx ↦ (ratio_deriv hx).differentiableAt)
  intro x hx
  change 0 ≤ x at hx
  rw [(ratio_deriv hx).deriv]
  change |1 / (1 + x) ^ 2| ≤ 1
  rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
  nlinarith

/-- Magnitude saturation is bounded even when the underlying value is signed. -/
def magnitude (x : ℝ) : ℝ := ratio |x|

/-- The magnitude response is globally one-Lipschitz, including its corner at zero. -/
theorem magnitude_lipschitz : LipschitzWith 1 magnitude := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  exact (ratio_lipschitz.dist_le_mul |x| (abs_nonneg x) |y| (abs_nonneg y)).trans
    (by simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using
      (abs_abs_sub_abs_le_abs_sub x y))

/-- The derivative of tanh is positive, calculated from sinh and cosh. -/
theorem tanh_deriv (x : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x)
    (Real.cosh_pos x).ne'
  convert h using 1
  · ext t
    exact Real.tanh_eq_sinh_div_cosh t
  · congr 1
    nlinarith [Real.cosh_sq_sub_sinh_sq x]

/-- A tanh value read is strictly increasing at every real argument. -/
theorem tanh_strictMono : StrictMono Real.tanh := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(tanh_deriv x).deriv]
  positivity

/-- The tanh read has global Lipschitz constant one, uniformly in the value. -/
theorem tanh_lipschitz : LipschitzWith 1 Real.tanh := by
  apply lipschitzWith_of_nnnorm_deriv_le (fun x ↦ (tanh_deriv x).differentiableAt)
  intro x
  rw [(tanh_deriv x).deriv]
  change |1 / Real.cosh x ^ 2| ≤ 1
  rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
  nlinarith [Real.one_le_cosh x]

end
end MindFormal.Saturation
