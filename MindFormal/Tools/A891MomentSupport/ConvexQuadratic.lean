import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecificLimits.Basic

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A891MomentSupport
noncomputable section
open Filter
open scoped Topology

/-- A convex quadratic approximation with bounded first derivative. The
parameter is positive; the variable itself is not capped or reflected. -/
def convexQuadratic (R x : ℝ) : ℝ := 2 * R * (Real.sqrt (R ^ 2 + x ^ 2) - R)
def convexFirst (R x : ℝ) : ℝ := 2 * R * x / Real.sqrt (R ^ 2 + x ^ 2)
def convexSecond (R x : ℝ) : ℝ := 2 * R ^ 3 / Real.sqrt (R ^ 2 + x ^ 2) ^ 3

theorem root_positive {R : ℝ} (hR : 0 < R) (x : ℝ) :
    0 < Real.sqrt (R ^ 2 + x ^ 2) :=
  Real.sqrt_pos.2 (by nlinarith [sq_nonneg x])

theorem root_ge_radius {R : ℝ} (hR : 0 < R) (x : ℝ) :
    R ≤ Real.sqrt (R ^ 2 + x ^ 2) := by
  have hs := Real.sq_sqrt (show 0 ≤ R ^ 2 + x ^ 2 by positivity)
  nlinarith [Real.sqrt_nonneg (R ^ 2 + x ^ 2), sq_nonneg x]

theorem root_ge_abs {R x : ℝ} : |x| ≤ Real.sqrt (R ^ 2 + x ^ 2) := by
  have hs := Real.sq_sqrt (show 0 ≤ R ^ 2 + x ^ 2 by positivity)
  nlinarith [Real.sqrt_nonneg (R ^ 2 + x ^ 2), sq_abs x, abs_nonneg x, sq_nonneg R]

theorem convex_smooth {R : ℝ} (hR : 0 < R) : ContDiff ℝ 2 (convexQuadratic R) := by
  unfold convexQuadratic
  exact contDiff_const.mul (((contDiff_const.add (contDiff_id.pow 2)).sqrt
    (fun x ↦ by nlinarith [sq_nonneg x])).sub contDiff_const)

theorem convex_derivative {R : ℝ} (hR : 0 < R) (x : ℝ) :
    HasDerivAt (convexQuadratic R) (convexFirst R x) x := by
  have hp : R ^ 2 + x ^ 2 ≠ 0 := by nlinarith [sq_nonneg x]
  have hd := ((((hasDerivAt_id x).pow 2).const_add (R ^ 2)).sqrt hp).sub_const R
  convert hd.const_mul (2 * R) using 1
  · rfl
  · dsimp [convexFirst]
    ring

theorem convex_second_derivative {R : ℝ} (hR : 0 < R) (x : ℝ) :
    HasDerivAt (convexFirst R) (convexSecond R x) x := by
  have hp : R ^ 2 + x ^ 2 ≠ 0 := by nlinarith [sq_nonneg x]
  have hr := (root_positive hR x).ne'
  have hd := (((hasDerivAt_id x).const_mul (2 * R)).div
    ((((hasDerivAt_id x).pow 2).const_add (R ^ 2)).sqrt hp)) hr
  convert hd using 1
  · rfl
  · dsimp [convexSecond]
    have hs := Real.sq_sqrt (show 0 ≤ R ^ 2 + x ^ 2 by positivity)
    field_simp
    nlinarith [hs]

theorem deriv_convex {R : ℝ} (hR : 0 < R) :
    deriv (convexQuadratic R) = convexFirst R :=
  funext fun x ↦ (convex_derivative hR x).deriv

theorem deriv_convex_first {R : ℝ} (hR : 0 < R) :
    deriv (convexFirst R) = convexSecond R :=
  funext fun x ↦ (convex_second_derivative hR x).deriv

theorem deriv_deriv_convex {R : ℝ} (hR : 0 < R) :
    deriv (deriv (convexQuadratic R)) = convexSecond R := by
  rw [deriv_convex hR]
  exact deriv_convex_first hR

@[simp] theorem convex_first_zero (R : ℝ) : convexFirst R 0 = 0 := by
  simp [convexFirst]

theorem convex_bounds {R : ℝ} (hR : 0 < R) (x : ℝ) :
    0 ≤ convexQuadratic R x ∧ convexQuadratic R x ≤ x ^ 2 := by
  have hr := root_ge_radius hR x
  have hs := Real.sq_sqrt (show 0 ≤ R ^ 2 + x ^ 2 by positivity)
  dsimp only [convexQuadratic]
  constructor
  · positivity
  · nlinarith [sq_nonneg (Real.sqrt (R ^ 2 + x ^ 2) - R)]

theorem convex_first_bound {R : ℝ} (hR : 0 < R) (x : ℝ) :
    |convexFirst R x| ≤ 2 * R := by
  rw [convexFirst, abs_div, abs_mul, abs_mul,
    abs_of_pos (root_positive hR x), abs_of_pos hR]
  norm_num only [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply (div_le_iff₀ (root_positive hR x)).2
  nlinarith [root_ge_abs (R := R) (x := x)]

theorem convex_first_nonneg {R x : ℝ} (hR : 0 < R) (hx : 0 ≤ x) :
    0 ≤ convexFirst R x := by unfold convexFirst; positivity

theorem convex_second_bounds {R : ℝ} (hR : 0 < R) (x : ℝ) :
    0 ≤ convexSecond R x ∧ convexSecond R x ≤ 2 := by
  have hr := root_ge_radius hR x
  have hp := root_positive hR x
  dsimp only [convexSecond]
  constructor
  · positivity
  · apply (div_le_iff₀ (pow_pos hp 3)).2
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le hr 3) (by norm_num)

/-- The exact dissipative generator estimate, with the full pool target
anywhere between zero and its original upper bound. -/
theorem convex_dissipation {R x target cap : ℝ} (hR : 0 < R)
    (hx : 0 ≤ x) (ht : target ≤ cap) :
    convexFirst R x * (target - x) ≤ cap ^ 2 - convexQuadratic R x := by
  let s := Real.sqrt (R ^ 2 + x ^ 2)
  have hspos : 0 < s := root_positive hR x
  have hs : s ^ 2 = R ^ 2 + x ^ 2 := Real.sq_sqrt (by positivity)
  have hsR : R ≤ s := root_ge_radius hR x
  have hfirst := convex_first_nonneg hR hx
  have htarget : convexFirst R x * (target - x) ≤ convexFirst R x * (cap - x) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right ht x) hfirst
  apply htarget.trans
  have hyoung : 2 * (R * x / s) * cap ≤ cap ^ 2 + (R * x / s) ^ 2 := by
    nlinarith [sq_nonneg (cap - R * x / s)]
  have hrest : (R * x / s) ^ 2 ≤ 2 * R * x ^ 2 / s - 2 * R * (s - R) := by
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hspos)).mp
    have hxs : x ^ 2 = s ^ 2 - R ^ 2 := by linarith
    field_simp [hspos.ne']
    rw [hxs]
    nlinarith [mul_nonneg (sq_nonneg R) (sq_nonneg (s - R))]
  dsimp only [convexFirst, convexQuadratic]
  change 2 * R * x / s * (cap - x) ≤ cap ^ 2 - 2 * R * (s - R)
  calc
    _ = 2 * (R * x / s) * cap - 2 * R * x ^ 2 / s := by ring
    _ ≤ cap ^ 2 + (R * x / s) ^ 2 - 2 * R * x ^ 2 / s :=
      sub_le_sub_right hyoung _
    _ ≤ _ := by linarith

theorem convex_rationalized {R : ℝ} (hR : 0 < R) (x : ℝ) :
    convexQuadratic R x = 2 * x ^ 2 / (Real.sqrt (1 + (x / R) ^ 2) + 1) := by
  have hr : Real.sqrt (R ^ 2 + x ^ 2) = R * Real.sqrt (1 + (x / R) ^ 2) := by
    calc
      _ = Real.sqrt (R ^ 2 * (1 + (x / R) ^ 2)) := by
        congr 1
        field_simp [hR.ne']
      _ = Real.sqrt (R ^ 2) * Real.sqrt (1 + (x / R) ^ 2) :=
        Real.sqrt_mul (sq_nonneg R) _
      _ = _ := by rw [Real.sqrt_sq_eq_abs, abs_of_pos hR]
  have hs := Real.sq_sqrt (show 0 ≤ 1 + (x / R) ^ 2 by positivity)
  have hd : Real.sqrt (1 + (x / R) ^ 2) + 1 ≠ 0 := by positivity
  unfold convexQuadratic
  rw [hr]
  apply (eq_div_iff hd).2
  have hs' : R ^ 2 * (Real.sqrt (1 + (x / R) ^ 2) ^ 2 - 1) = x ^ 2 := by
    rw [hs]
    field_simp
    ring
  nlinarith only [hs']

/-- The approximation tends to the square without a deterministic bound
on the random start or on the activity path. -/
theorem convex_tendsto (x : ℝ) :
    Tendsto (fun R : ℝ ↦ convexQuadratic R x) atTop (𝓝 (x ^ 2)) := by
  have hx : Tendsto (fun R : ℝ ↦ x / R) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_const_nhds (x := x)).mul tendsto_inv_atTop_zero
  have hu : Tendsto (fun R : ℝ ↦ 1 + (x / R) ^ 2) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hx.pow 2)
  have hs := (Real.continuous_sqrt.tendsto (1 : ℝ)).comp hu
  have hl := (tendsto_const_nhds (x := 2 * x ^ 2)).div
    (hs.add tendsto_const_nhds) (by norm_num : Real.sqrt 1 + 1 ≠ 0)
  have he : 2 * x ^ 2 / (Real.sqrt 1 + 1) = x ^ 2 := by rw [Real.sqrt_one]; ring
  rw [he] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  exact (convex_rationalized hR x).symm

end
end MindFormal.A891MomentSupport
