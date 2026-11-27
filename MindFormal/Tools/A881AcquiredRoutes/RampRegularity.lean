import MindFormal.Tools.A881AcquiredRoutes.RampBank
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.Analysis.Calculus.FDeriv.Measurable
set_option linter.style.header false

/-! The activity ramp has its actual corner at t₀. Lipschitz regularity
suffices for its finite-energy control; the solved rows and traces are C1.
-/
namespace MindFormal.A881AcquiredRoutes
noncomputable section
open Set MeasureTheory

theorem ramp_lipschitz (t₀ : ℝ) : LipschitzWith ‖t₀⁻¹‖₊ (ramp t₀) := by
  have h : LipschitzWith ‖t₀⁻¹‖₊ (fun t : ℝ => t / t₀) := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro x y
    simp only [Real.dist_eq, ← sub_div, abs_div, coe_nnnorm, Real.norm_eq_abs, abs_inv]
    rw [div_eq_mul_inv, mul_comm]
  exact h.min_const 1

theorem activityRamp_lipschitz (a t₀ : ℝ) :
    LipschitzWith (‖a‖₊ * ‖t₀⁻¹‖₊) (fun t => a * ramp t₀ t) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  calc
    dist (a * ramp t₀ x) (a * ramp t₀ y) =
        |a| * dist (ramp t₀ x) (ramp t₀ y) := by
      rw [Real.dist_eq, ← mul_sub, abs_mul, Real.dist_eq]
    _ ≤ |a| * (‖t₀⁻¹‖ * dist x y) :=
      mul_le_mul_of_nonneg_left ((ramp_lipschitz t₀).dist_le_mul x y) (abs_nonneg _)
    _ = _ := by simp only [NNReal.coe_mul, coe_nnnorm, Real.norm_eq_abs]; ring

theorem activityRamp_ac (a t₀ H : ℝ) :
    AbsolutelyContinuousOnInterval (fun t => a * ramp t₀ t) 0 H :=
  (activityRamp_lipschitz a t₀).lipschitzOnWith.absolutelyContinuousOnInterval

theorem contDiff_of_continuous_derivative {f f' : ℝ → ℝ}
    (hd : ∀ t, HasDerivAt f (f' t) t) (hc : Continuous f') : ContDiff ℝ 1 f := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun t => (hd t).differentiableAt, ?_⟩
  have he : deriv f = f' := funext fun t => (hd t).deriv
  rwa [he]

theorem traceRamp_contDiff (ρ t₀ : ℝ) : ContDiff ℝ 1 (traceRamp ρ t₀) := by
  apply contDiff_of_continuous_derivative (traceRamp_derivative ρ t₀)
  exact continuous_const.mul ((ramp_continuous t₀).sub (traceRamp_continuous ρ t₀))

theorem rampRow_contDiff {I : Type*} [Fintype I]
    (m β ρ t₀ : ℝ) (a U : I → ℝ) (i : I) : ContDiff ℝ 1 (rampRow m β ρ t₀ a U i) := by
  apply contDiff_of_continuous_derivative (rampRow_derivative m β ρ t₀ a U i)
  have hf := traceRamp_continuous ρ t₀
  have hz := ramp_continuous t₀
  have hk := rampRow_continuous m β ρ t₀ a U i
  unfold rampRowCoefficient rampRowForcing
  fun_prop

end
end MindFormal.A881AcquiredRoutes
