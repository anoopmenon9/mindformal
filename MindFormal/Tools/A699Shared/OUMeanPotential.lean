import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory

def ouScale (ν χ T x : ℝ) : ℝ := Real.exp (ν * (x - T) ^ 2 / χ ^ 2)
def ouMass (ν χ T x : ℝ) : ℝ :=
  ∫ w in (0 : ℝ)..x, Real.exp (-(ν * (w - T) ^ 2 / χ ^ 2))
def ouKernel (ν χ T x : ℝ) : ℝ := ouScale ν χ T x * ouMass ν χ T x

/-- The explicit reflected OU mean-passage potential in SI5, defined also
outside the physical interval for use as a smooth Itô test. This definition
does not assume any passage law or its expected value. -/
def ouMeanPotential (ν χ T α x : ℝ) : ℝ :=
  (2 / χ ^ 2) * ∫ y in x..α, ouKernel ν χ T y

theorem ouScale_hasDerivAt (ν χ T x : ℝ) :
    HasDerivAt (ouScale ν χ T)
      ((2 * ν * (x - T) / χ ^ 2) * ouScale ν χ T x) x := by
  have hp : HasDerivAt (fun y : ℝ ↦ ν * (y - T) ^ 2 / χ ^ 2)
      (2 * ν * (x - T) / χ ^ 2) x := by
    convert ((((hasDerivAt_id x).sub_const T).pow 2).const_mul ν).div_const (χ ^ 2)
      using 1 <;> first | rfl | (simp only [id_eq]; ring)
  change HasDerivAt (fun y : ℝ ↦ Real.exp (ν * (y - T) ^ 2 / χ ^ 2)) _ x
  convert hp.exp using 1
  dsimp [ouScale]
  ring

theorem ouMass_hasDerivAt (ν χ T x : ℝ) :
    HasDerivAt (ouMass ν χ T) (Real.exp (-(ν * (x - T) ^ 2 / χ ^ 2))) x := by
  exact (show Continuous (fun w : ℝ ↦ Real.exp (-(ν * (w - T) ^ 2 / χ ^ 2))) by
    fun_prop).integral_hasStrictDerivAt 0 x |>.hasDerivAt

theorem ouKernel_hasDerivAt (ν χ T x : ℝ) :
    HasDerivAt (ouKernel ν χ T)
      ((2 * ν * (x - T) / χ ^ 2) * ouKernel ν χ T x + 1) x := by
  have h := (ouScale_hasDerivAt ν χ T x).mul (ouMass_hasDerivAt ν χ T x)
  have he : ouScale ν χ T x * Real.exp (-(ν * (x - T) ^ 2 / χ ^ 2)) = 1 := by
    rw [ouScale, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  convert h using 1 <;> first | rfl | (simp only [ouKernel, he]; ring)

theorem ouKernel_continuous (ν χ T : ℝ) : Continuous (ouKernel ν χ T) :=
  continuous_iff_continuousAt.mpr fun x ↦ (ouKernel_hasDerivAt ν χ T x).continuousAt

theorem ouMeanPotential_hasDerivAt (ν χ T α x : ℝ) :
    HasDerivAt (ouMeanPotential ν χ T α) (-(2 / χ ^ 2) * ouKernel ν χ T x) x := by
  have hc := ouKernel_continuous ν χ T
  change HasDerivAt (fun z ↦ (2 / χ ^ 2) * ∫ y in z..α, ouKernel ν χ T y) _ x
  convert (intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable x α)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_mul (2 / χ ^ 2) using 1
  ring

theorem ouMeanPotential_deriv (ν χ T α : ℝ) :
    deriv (ouMeanPotential ν χ T α) = fun x ↦ -(2 / χ ^ 2) * ouKernel ν χ T x :=
  funext fun x ↦ (ouMeanPotential_hasDerivAt ν χ T α x).deriv

theorem ouMeanPotential_deriv2 (ν χ T α x : ℝ) :
    deriv (deriv (ouMeanPotential ν χ T α)) x =
      -(2 / χ ^ 2) * ((2 * ν * (x - T) / χ ^ 2) * ouKernel ν χ T x + 1) := by
  rw [ouMeanPotential_deriv]
  exact ((ouKernel_hasDerivAt ν χ T x).const_mul _).deriv

theorem ouMeanPotential_smooth (ν χ T α : ℝ) :
    ContDiff ℝ 2 (ouMeanPotential ν χ T α) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (ouMeanPotential_hasDerivAt ν χ T α x).differentiableAt,
    by norm_num, ?_⟩
  rw [ouMeanPotential_deriv, contDiff_one_iff_deriv]
  refine ⟨fun x ↦ ((ouKernel_hasDerivAt ν χ T x).const_mul _).differentiableAt, ?_⟩
  have he : deriv (fun x ↦ -(2 / χ ^ 2) * ouKernel ν χ T x) =
      fun x ↦ -(2 / χ ^ 2) *
        ((2 * ν * (x - T) / χ ^ 2) * ouKernel ν χ T x + 1) :=
    funext fun x ↦ ((ouKernel_hasDerivAt ν χ T x).const_mul _).deriv
  rw [he]
  exact continuous_const.mul ((continuous_const.mul (continuous_id.sub continuous_const)
    |>.div_const _).mul (ouKernel_continuous ν χ T) |>.add continuous_const)

/-- The SI5 potential has zero normal derivative at the reflecting floor,
zero value at the absorbing level, and generator exactly minus one.
Only nonzero noise is required for these identities. Consumers combine
this computed test with scalar_row_ito and floor_stieltjes_zero; no
martingale, integrability, or expectation identity is a premise here. -/
theorem ouMeanPotential_boundary_generator (ν χ T α : ℝ) (hχ : χ ≠ 0) :
    deriv (ouMeanPotential ν χ T α) 0 = 0 ∧
      ouMeanPotential ν χ T α α = 0 ∧
      ∀ x, (χ ^ 2 / 2) * deriv (deriv (ouMeanPotential ν χ T α)) x +
        ν * (T - x) * deriv (ouMeanPotential ν χ T α) x = -1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [ouMeanPotential_deriv, ouKernel, ouMass]
  · simp [ouMeanPotential]
  · intro x
    rw [ouMeanPotential_deriv2, ouMeanPotential_deriv]
    field_simp
    ring

theorem ouMeanPotential_nonneg (ν χ T α x : ℝ) (hx : 0 ≤ x) (hxα : x ≤ α) :
    0 ≤ ouMeanPotential ν χ T α x := by
  apply mul_nonneg (div_nonneg (by norm_num) (sq_nonneg χ))
  apply intervalIntegral.integral_nonneg hxα
  intro y hy
  apply mul_nonneg (Real.exp_pos _).le
  exact intervalIntegral.integral_nonneg_of_forall (hx.trans hy.1) fun _ ↦ (Real.exp_pos _).le

end
end MindFormal.A699Shared
