import MindFormal.Tools.A699Shared.Quadrature
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal Topology Nat

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def coefficientMass (L : C(ℝ, E →L[ℝ] E)) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, ‖L s‖

theorem coefficientMass_continuous (L : C(ℝ, E →L[ℝ] E)) :
    Continuous (coefficientMass L) :=
  intervalIntegral.continuous_primitive (L.continuous.norm.intervalIntegrable) 0

theorem coefficientMass_deriv (L : C(ℝ, E →L[ℝ] E)) (t : ℝ) :
    HasDerivAt (coefficientMass L) ‖L t‖ t :=
  intervalIntegral.integral_hasDerivAt_right (L.continuous.norm.intervalIntegrable _ _)
    L.continuous.norm.stronglyMeasurable.stronglyMeasurableAtFilter
    L.continuous.norm.continuousAt

theorem coefficientMass_zero (L : C(ℝ, E →L[ℝ] E)) : coefficientMass L 0 = 0 := by
  simp [coefficientMass]

theorem coefficientMass_nonneg (L : C(ℝ, E →L[ℝ] E)) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ coefficientMass L t :=
  intervalIntegral.integral_nonneg ht (fun _ _ ↦ norm_nonneg _)

theorem coefficientMass_mono (L : C(ℝ, E →L[ℝ] E)) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) : coefficientMass L s ≤ coefficientMass L t := by
  apply intervalIntegral.integral_mono_interval le_rfl hs hst _
    (L.continuous.norm.intervalIntegrable _ _)
  exact Filter.Eventually.of_forall (fun _ ↦ norm_nonneg _)

theorem integral_coefficientMass_pow (L : C(ℝ, E →L[ℝ] E)) (t : ℝ) (j : ℕ) :
    (∫ s in (0 : ℝ)..t, ‖L s‖ * coefficientMass L s ^ j) =
      coefficientMass L t ^ (j + 1) / (j + 1) := by
  have he := intervalIntegral.integral_comp_mul_deriv
    (a := 0) (b := t) (f := coefficientMass L) (f' := fun s ↦ ‖L s‖)
    (g := fun z : ℝ ↦ z ^ j) (fun s _ ↦ coefficientMass_deriv L s)
    L.continuous.norm.continuousOn (by fun_prop)
  simpa only [Function.comp_apply, mul_comm, coefficientMass_zero, integral_pow,
    zero_pow (by omega : j + 1 ≠ 0),
    sub_zero] using he

/-- The ordered operator integrals in H4. Multiplication is composition,
with the latest time on the left. Each coefficient uses only earlier
coefficients and an ordinary integral of the specified generator. -/
def orderedTerm (L : C(ℝ, E →L[ℝ] E)) : ℕ → C(ℝ, E →L[ℝ] E)
  | 0 => ContinuousMap.const _ 1
  | j + 1 => ⟨fun t ↦ ∫ s in (0 : ℝ)..t, L s * orderedTerm L j s,
      intervalIntegral.continuous_primitive
        ((L.continuous.mul (orderedTerm L j).continuous).intervalIntegrable) 0⟩

/-- The factorial bound uses the integral of the generator norm, rather
than a constant-envelope replacement. No commutation of generators at
different times is assumed. -/
theorem orderedTerm_bound (L : C(ℝ, E →L[ℝ] E)) (j : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖orderedTerm L j t‖ ≤ coefficientMass L t ^ j / j ! := by
  induction j generalizing t with
  | zero =>
    simpa [orderedTerm, ContinuousLinearMap.one_def] using
      (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := E))
  | succ j ih =>
    change ‖∫ s in (0 : ℝ)..t, L s * orderedTerm L j s‖ ≤ _
    apply (intervalIntegral.norm_integral_le_integral_norm ht).trans
    calc
      _ ≤ ∫ s in (0 : ℝ)..t, ‖L s‖ * (coefficientMass L s ^ j / j !) := by
        apply intervalIntegral.integral_mono_on ht
          ((L.continuous.mul (orderedTerm L j).continuous).norm.intervalIntegrable _ _)
          ((L.continuous.norm.mul
            (((coefficientMass_continuous L).pow j).div_const _)).intervalIntegrable _ _)
        intro s hs
        exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (ih hs.1) (norm_nonneg _))
      _ = coefficientMass L t ^ (j + 1) / (j + 1)! := by
        simp only [← mul_div_assoc]
        rw [intervalIntegral.integral_div, integral_coefficientMass_pow]
        simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        rw [div_div]

end
end MindFormal.A699Shared
