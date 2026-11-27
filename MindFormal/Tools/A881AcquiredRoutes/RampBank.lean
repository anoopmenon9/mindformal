import MindFormal.Tools.ReceiptTiming.ScalarVariation
import Mathlib.Tactic
set_option linter.style.header false

/-! The continuous zero-start R1c/R9 reference.  The scalar coefficient
is solved, rather than choosing a relation matrix.  All incoming rows and
their diagonal entries use the same full two-term equation. -/
namespace MindFormal.A881AcquiredRoutes
noncomputable section
open Set MeasureTheory
open scoped BigOperators

def ramp (t₀ t : ℝ) : ℝ := min (t / t₀) 1
def traceRamp (ρ t₀ : ℝ) : ℝ → ℝ :=
  ReceiptTiming.scalarSolution (fun _ => -ρ) (fun t => ρ * ramp t₀ t) 0

theorem ramp_continuous (t₀ : ℝ) : Continuous (ramp t₀) := by unfold ramp; fun_prop

theorem ramp_bounds {t₀ t : ℝ} (ht₀ : 0 < t₀) (ht : 0 ≤ t) :
    0 ≤ ramp t₀ t ∧ ramp t₀ t ≤ 1 :=
  ⟨le_min (div_nonneg ht ht₀.le) zero_le_one, min_le_right _ _⟩

theorem traceRamp_derivative (ρ t₀ t : ℝ) :
    HasDerivAt (traceRamp ρ t₀) (ρ * (ramp t₀ t - traceRamp ρ t₀ t)) t := by
  apply (ReceiptTiming.scalarSolution_deriv (fun _ => -ρ) (fun t => ρ * ramp t₀ t)
    continuous_const (continuous_const.mul (ramp_continuous t₀)) 0 t).congr_deriv
  change -ρ * traceRamp ρ t₀ t + ρ * ramp t₀ t = _
  ring

theorem traceRamp_continuous (ρ t₀ : ℝ) : Continuous (traceRamp ρ t₀) :=
  continuous_iff_continuousAt.mpr fun t => (traceRamp_derivative ρ t₀ t).continuousAt

theorem traceRamp_zero (ρ t₀ : ℝ) : traceRamp ρ t₀ 0 = 0 :=
  ReceiptTiming.scalarSolution_zero _ _ _

theorem traceRamp_convolution (ρ t₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    traceRamp ρ t₀ t = ρ * ∫ s in (0 : ℝ)..t,
      Real.exp (-ρ * (t - s)) * ramp t₀ s := by
  have hv := ReceiptTiming.scalar_variation ht (fun _ => -ρ)
    (fun s => ρ * ramp t₀ s) (traceRamp ρ t₀) continuous_const
    (continuous_const.mul (ramp_continuous t₀)) (traceRamp_continuous ρ t₀)
    (fun s _ => (traceRamp_derivative ρ t₀ s).congr_deriv (by ring))
  rw [traceRamp_zero] at hv
  simp only [mul_zero, zero_add, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hv
  rw [hv, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  rw [show t * -ρ - s * -ρ = -ρ * (t - s) by ring]
  ring

theorem traceRamp_nonnegative {ρ t₀ t : ℝ} (hρ : 0 ≤ ρ) (ht₀ : 0 < t₀) (ht : 0 ≤ t) :
    0 ≤ traceRamp ρ t₀ t := by
  rw [traceRamp_convolution ρ t₀ ht]
  apply mul_nonneg hρ
  apply intervalIntegral.integral_nonneg ht
  intro s hs
  exact mul_nonneg (Real.exp_pos _).le (ramp_bounds ht₀ hs.1).1

variable {I : Type*} [Fintype I]

def rampRowCoefficient (m β ρ t₀ : ℝ) (a _U : I → ℝ) (i : I) (t : ℝ) : ℝ :=
  -m * ramp t₀ t * ((1 - β) * (∑ j, a j ^ 2) * traceRamp ρ t₀ t + β * a i)
def rampRowForcing (m β ρ t₀ : ℝ) (a U : I → ℝ) (i : I) (t : ℝ) : ℝ :=
  m * traceRamp ρ t₀ t * ((1 - β) * U i + β * a i * ramp t₀ t)
def rampRow (m β ρ t₀ : ℝ) (a U : I → ℝ) (i : I) : ℝ → ℝ :=
  ReceiptTiming.scalarSolution (rampRowCoefficient m β ρ t₀ a U i)
    (rampRowForcing m β ρ t₀ a U i) 0
def rampRelation (m β ρ t₀ : ℝ) (a U : I → ℝ) (t : ℝ) (i j : I) : ℝ :=
  a j * rampRow m β ρ t₀ a U i t

theorem rampRow_derivative (m β ρ t₀ : ℝ) (a U : I → ℝ) (i : I) (t : ℝ) :
    HasDerivAt (rampRow m β ρ t₀ a U i)
      (rampRowCoefficient m β ρ t₀ a U i t * rampRow m β ρ t₀ a U i t +
        rampRowForcing m β ρ t₀ a U i t) t := by
  have hf := traceRamp_continuous ρ t₀
  have hz := ramp_continuous t₀
  exact ReceiptTiming.scalarSolution_deriv _ _ (by unfold rampRowCoefficient; fun_prop)
    (by unfold rampRowForcing; fun_prop) 0 t

theorem rampRow_continuous (m β ρ t₀ : ℝ) (a U : I → ℝ) (i : I) :
    Continuous (rampRow m β ρ t₀ a U i) :=
  continuous_iff_continuousAt.mpr fun t => (rampRow_derivative m β ρ t₀ a U i t).continuousAt

theorem rampRelation_zero (m β ρ t₀ : ℝ) (a U : I → ℝ) (i j : I) :
    rampRelation m β ρ t₀ a U 0 i j = 0 := by
  simp [rampRelation, rampRow, ReceiptTiming.scalarSolution_zero]

/-- Direct substitution into full signed II, including every self-link,
the prediction loss, and the receiver's binding term. -/
theorem rampRelation_full_II (m β ρ t₀ : ℝ) (a U : I → ℝ) (i j : I) (t : ℝ) :
    HasDerivAt (fun s => rampRelation m β ρ t₀ a U s i j)
      (m * ((1 - β) * (U i - ∑ l, rampRelation m β ρ t₀ a U t i l *
          (a l * ramp t₀ t)) * (a j * traceRamp ρ t₀ t) +
        β * (a i * ramp t₀ t) *
          (a j * traceRamp ρ t₀ t - rampRelation m β ρ t₀ a U t i j))) t := by
  apply ((rampRow_derivative m β ρ t₀ a U i t).const_mul (a j)).congr_deriv
  have hs : (∑ l, rampRelation m β ρ t₀ a U t i l * (a l * ramp t₀ t)) =
      rampRow m β ρ t₀ a U i t * ramp t₀ t * ∑ l, a l ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    unfold rampRelation
    ring
  rw [hs]
  unfold rampRowCoefficient rampRowForcing rampRelation
  ring

theorem rampRow_integral (m β ρ t₀ : ℝ) (a U : I → ℝ) (i : I)
    {t : ℝ} (ht : 0 ≤ t) :
    rampRow m β ρ t₀ a U i t =
      ∫ s in (0 : ℝ)..t,
        Real.exp ((∫ v in (0 : ℝ)..t, rampRowCoefficient m β ρ t₀ a U i v) -
          ∫ v in (0 : ℝ)..s, rampRowCoefficient m β ρ t₀ a U i v) *
          rampRowForcing m β ρ t₀ a U i s := by
  have hf := traceRamp_continuous ρ t₀
  have hz := ramp_continuous t₀
  have hv := ReceiptTiming.scalar_variation ht (rampRowCoefficient m β ρ t₀ a U i)
    (rampRowForcing m β ρ t₀ a U i) (rampRow m β ρ t₀ a U i)
    (by unfold rampRowCoefficient; fun_prop) (by unfold rampRowForcing; fun_prop)
    (rampRow_continuous m β ρ t₀ a U i) (fun s _ => rampRow_derivative m β ρ t₀ a U i s)
  simpa only [rampRow, ReceiptTiming.scalarSolution_zero, mul_zero, zero_add] using hv

end
end MindFormal.A881AcquiredRoutes
