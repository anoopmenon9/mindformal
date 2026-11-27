import MindFormal.Chapters.Ch07Concepts.CoholdingRamp
import MindFormal.Example.Coholding.Primitives
set_option linter.style.header false

/-! The C5 ramp is identified with all four kinds of native coefficient
rows. Controls will be constructed from this reference, rather than entered
as an assumed controlled equation or as an acquired relation bank. -/

namespace MindFormal.ConceptPreparation
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
open AccessibleOutcome CoholdingExample

variable {N : ℕ}

/-- The proposed full state from the plain start. All finite relation rows
and their diagonals are retained, as are the value and D4 coordinates. -/
def rampState (P : Parameters) (t₀ : ℝ) (a U : Fin N → ℝ)
    (t : ℝ) : CoholdingExample.State N
  | .inl ij => rampRow P.m (9 / 10) P.rate t₀ a U ij.1 t ij.2
  | .inr (.inl i) => a i * ramp t₀ t
  | .inr (.inr (.inl _)) => 0
  | .inr (.inr (.inr il)) => a il.1 * rampTrace P.rate t₀ t

theorem rampState_zero (P : Parameters) (t₀ : ℝ) (a U : Fin N → ℝ) :
    rampState P t₀ a U 0 = 0 := by
  ext c
  rcases c with ij | (i | (iba | il)) <;>
    simp [rampState, rampRow, rowScalar_zero, ramp_zero, rampTrace_zero]

theorem rampState_continuous (P : Parameters) (t₀ : ℝ) (a U : Fin N → ℝ) :
    Continuous (rampState P t₀ a U) := by
  apply continuous_pi
  intro c
  rcases c with ij | (i | (iba | il))
  · exact rampRow_continuous P.m (9 / 10) P.rate t₀ a U ij.1 ij.2
  · exact continuous_const.mul (ramp_continuous t₀)
  · exact continuous_const
  · exact continuous_const.mul (rampTrace_continuous P.rate t₀)

theorem rampState_ac (P : Parameters) (t₀ H : ℝ) (a U : Fin N → ℝ)
    (c : CoordinateIndex (Fin N) 1 Unit Unit) :
    AbsolutelyContinuousOnInterval (fun t ↦ rampState P t₀ a U t c) 0 H := by
  rcases c with ij | (i | (iba | il))
  · exact rampRow_ac P.m (9 / 10) P.rate t₀ H a U ij.1 ij.2
  · exact (ramp_ac t₀ H).const_mul (a i)
  · exact (LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
  · exact (rampTrace_ac P.rate t₀ H).const_mul (a il.1)

theorem rampState_physical (P : Parameters) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (a U : Fin N → ℝ) (ha : ∀ i, 0 ≤ a i) {t : ℝ} (ht : 0 ≤ t) :
    PhysicalMindState (rampState P t₀ a U t) := by
  have hr : 0 < (P.rate : ℝ) := by exact_mod_cast P.rate_pos
  exact ⟨fun i ↦ mul_nonneg (ha i) (ramp_bounds ht₀ ht).1,
    fun i l ↦ mul_nonneg (ha i) (rampTrace_bounds hr ht₀ ht).1⟩

/-- Source-to-coefficient identification for full II on the proposed path.
Its proof reduces the admitted drive/gain/presence, rather than assuming a
native reference equation or treating the whole as an assigned edge. -/
theorem rampState_relation_hasDerivAt (P : Parameters) (e t₀ : ℝ)
    (a U : Fin N → ℝ) (i j : Fin N) (t : ℝ) :
    HasDerivAt (fun t ↦ rampState P t₀ a U t (.inl (i, j)))
      (assembledDrift (coefficients N P e) U 0 (rampState P t₀ a U t) (.inl (i, j))) t := by
  apply (rampRow_hasDerivAt P.m (9 / 10) P.rate t₀ a U i j t).congr_deriv
  simp only [assembledDrift, Sum.elim_inl, coefficients_gain, coefficients_presence,
    coefficients_drive, coefficients_beta, Pi.zero_apply, zero_div, add_zero,
    mindTrace, mindActivity, mindRelation, rampState]
  ring

/-- With no primary delivery, the complete III residual is zero on the
zero-value comparison, while every value innovation remains in the actual run. -/
theorem rampState_value_drift (P : Parameters) (e t₀ : ℝ) (a U : Fin N → ℝ)
    (i : Fin N) (b : Fin 1) (τ : Unit) (t : ℝ) :
    assembledDrift (coefficients N P e) U 0 (rampState P t₀ a U t)
      (.inr (.inr (.inl (i, b, τ)))) = 0 := by
  change (coefficients N P e).presence _ * (coefficients N P e).η b *
    (coefficients N P e).response (assembledResidual _ _ _ τ) b = 0
  rw [coefficients_response]
  simp [assembledResidual, coefficients_reward, mindValue, rampState]

theorem rampState_trace_hasDerivAt (P : Parameters) (e t₀ : ℝ)
    (a U : Fin N → ℝ) (i : Fin N) (l : Unit) (t : ℝ) :
    HasDerivAt (fun t ↦ rampState P t₀ a U t (.inr (.inr (.inr (i, l)))))
      (assembledDrift (coefficients N P e) U 0 (rampState P t₀ a U t)
        (.inr (.inr (.inr (i, l))))) t := by
  apply ((rampTrace_hasDerivAt P.rate t₀ t).const_mul (a i)).congr_deriv
  simp only [assembledDrift, Sum.elim_inr, coefficients_rate,
    mindActivity, mindTrace, rampState]
  ring

/-- Primitive admission yields the physical regularity used by the existing
solver's extension. This derives regularity from finite source data. -/
theorem coefficientRegular (N : ℕ) (P : Parameters) :
    PhysicalCoefficientRegularity (coefficients N P 1) :=
  canonicalPresence_regular_of_primitives (mind N P 1).drift
    (admission N P (show (0 : ℝ) < 1 by norm_num)).regular
    (admission N P (show (0 : ℝ) < 1 by norm_num)).presence_derivative_lipschitz

/-- Continuous full forcing used only to make the raw control total at all
real times. On every physical nonnegative-time reference it is the actual
admitted full drift, as proved next. -/
def rampForcing (P : Parameters) (t₀ : ℝ) (a U : Fin N → ℝ) (t : ℝ) :
    CoholdingExample.State N :=
  assembledDrift (extendMindData (coefficients N P 1)) U 0 (rampState P t₀ a U t)

set_option maxHeartbeats 1000000 in
-- The physical extension is unfolded once to identify its full assembled drift.
theorem rampForcing_continuous (P : Parameters) (t₀ : ℝ) (a U : Fin N → ℝ) :
    Continuous (rampForcing P t₀ a U) := by
  exact (assembledDrift_localLipschitz (extendMindData (coefficients N P 1))
    (extendMindData_regular _ (coefficientRegular N P))).continuous.comp
      (continuous_const.prodMk (continuous_const.prodMk (rampState_continuous P t₀ a U)))

theorem rampForcing_eq (P : Parameters) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (a U : Fin N → ℝ) (ha : ∀ i, 0 ≤ a i) (hU : ∀ i, 0 ≤ U i)
    {t : ℝ} (ht : 0 ≤ t) (e : ℝ) :
    rampForcing P t₀ a U t =
      assembledDrift (coefficients N P e) U 0 (rampState P t₀ a U t) := by
  exact extendMindData_drift_eq (coefficients N P e) U 0 (rampState P t₀ a U t)
    hU (by intro i; simp) (rampState_physical P ht₀ a U ha ht).2

end
end MindFormal.ConceptPreparation
