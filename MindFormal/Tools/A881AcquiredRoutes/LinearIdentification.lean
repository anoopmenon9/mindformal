import MindFormal.Tools.A881AcquiredRoutes.ProjectiveBranches
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.Deriv.Prod
set_option linter.style.header false

/-! Identification with an exponential under a nonconstant time change.
The trajectory supplies only its differential equation and initial state. -/
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.A881AcquiredRoutes
noncomputable section
open Set MeasureTheory NormedSpace Matrix
open scoped NNReal

def accumulatedClock (a : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, a s

theorem accumulatedClock_derivative (a : ℝ → ℝ) (ha : Continuous a) (t : ℝ) :
    HasDerivAt (accumulatedClock a) (a t) t :=
  intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable _ _)
    ha.stronglyMeasurable.stronglyMeasurableAtFilter ha.continuousAt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem time_changed_linear_identification (A : E →L[ℝ] E) (a : ℝ → ℝ)
    (ha : Continuous a) (M : ℝ≥0) (hM : ∀ t, |a t| ≤ M)
    {H : ℝ} (_hH : 0 ≤ H) (y : ℝ → E)
    (hy : ContinuousOn y (Icc 0 H))
    (hd : ∀ t ∈ Ico (0 : ℝ) H,
      HasDerivWithinAt y (a t • A (y t)) (Ici t) t) :
    ∀ t ∈ Icc (0 : ℝ) H,
      y t = exp (accumulatedClock a t • A) (y 0) := by
  let z := fun t => exp (accumulatedClock a t • A) (y 0)
  have hz (t : ℝ) : HasDerivAt z (a t • A (z t)) t := by
    have he := ((hasDerivAt_exp_smul_const' A (accumulatedClock a t)).scomp t
      (accumulatedClock_derivative a ha t)).clm_apply (hasDerivAt_const t (y 0))
    simpa [z, mul_apply_eq_comp] using he
  have hz0 : z 0 = y 0 := by simp [z, accumulatedClock]
  have hl (t : ℝ) : LipschitzWith (M * ‖A‖₊) (fun u => a t • A u) := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    calc
      dist (a t • A u) (a t • A v) = |a t| * dist (A u) (A v) := by
        simp only [dist_smul₀, Real.norm_eq_abs]
      _ ≤ (M : ℝ) * (‖A‖ * dist u v) :=
        mul_le_mul (hM t) (A.lipschitzWith.dist_le_mul u v) (dist_nonneg) M.coe_nonneg
      _ = (M * ‖A‖₊ : ℝ≥0) * dist u v := by simp; ring
  have hb := dist_le_of_trajectories_ODE (δ := 0) hl hy hd
    (fun t _ => (hz t).continuousAt.continuousWithinAt)
    (fun t _ => (hz t).hasDerivWithinAt) (by rw [hz0]; simp)
  intro t ht
  exact dist_le_zero.mp (by simpa only [zero_mul] using hb t ht)

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Coordinate equations for an actual finite trajectory suffice.  No
matrix-exponential identity is an input to this theorem. -/
theorem matrix_time_change (B : Matrix I I ℝ) (a : ℝ → ℝ)
    (ha : Continuous a) (M : ℝ≥0) (hM : ∀ t, |a t| ≤ M)
    {H : ℝ} (hH : 0 ≤ H) (y : ℝ → I → ℝ)
    (hy : ContinuousOn y (Icc 0 H))
    (hd : ∀ t ∈ Ico (0 : ℝ) H, ∀ i,
      HasDerivWithinAt (fun s => y s i) (a t * (B *ᵥ y t) i) (Ici t) t) :
    ∀ t ∈ Icc (0 : ℝ) H,
      y t = NormedSpace.exp (accumulatedClock a t • B) *ᵥ y 0 := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : I => ℝ)
  have hb := time_changed_linear_identification (A617Judgment.matrixOperator B)
    a ha M hM hH (fun t => e.symm (y t)) (e.symm.continuous.comp_continuousOn hy)
    (fun t ht => by
      have hh := e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t
        (hasDerivWithinAt_pi.mpr (hd t ht))
      apply hh.congr_deriv
      ext i
      rfl)
  intro t ht
  have hh := congrArg WithLp.ofLp (hb t ht)
  rw [← A617Judgment.matrixOperator_smul, ← A617Judgment.matrixOperator_exp] at hh
  exact hh

end
end MindFormal.A881AcquiredRoutes
