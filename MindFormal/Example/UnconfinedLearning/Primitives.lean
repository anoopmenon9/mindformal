import MindFormal.Equations.AdmittedMind
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
set_option linter.style.header false

/-! The exact primitive coefficients of ST6 with the ST13 replacements.
This module defines the instance and verifies its transform, but does not
yet prove `InstanceAdmission`, construct a global run, or identify V records.
-/

namespace MindFormal.UnconfinedLearning
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev Coord := CoordinateIndex (Fin 1) 2 Unit Unit

/-- The source's smooth positive transform `z exp(-1/z)` above zero. -/
def transform : InputTransform where
  ψ z := z * expNegInvGlue z
  nonneg z := by
    by_cases hz : z ≤ 0
    · simp [expNegInvGlue.zero_of_nonpos hz]
    · exact mul_nonneg (le_of_not_ge hz) (expNegInvGlue.nonneg _)
  zero_of_nonpos z hz := by simp [expNegInvGlue.zero_of_nonpos hz]
  increasing := by
    intro x hx y hy hxy
    exact (mul_lt_mul_of_pos_right hxy (expNegInvGlue.pos_of_pos hx)).trans_le
      (mul_le_mul_of_nonneg_left (expNegInvGlue.monotone hxy.le) hy.le)

theorem transform_formula (z : ℝ) : transform.ψ z =
    if 0 < z then z * Real.exp (-1 / z) else 0 := by
  by_cases hz : 0 < z
  · simp [transform, expNegInvGlue, hz, div_eq_mul_inv]
  · simp [transform, expNegInvGlue.zero_of_nonpos (le_of_not_gt hz), hz]

theorem transform_smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) transform.ψ :=
  contDiff_id.mul expNegInvGlue.contDiff

theorem transform_linear_bound (z : ℝ) : |transform.ψ z| ≤ |z| := by
  by_cases hz : z ≤ 0
  · rw [transform.zero_of_nonpos z hz, abs_zero]
    exact abs_nonneg _
  · have hz' : 0 < z := lt_of_not_ge hz
    have he : expNegInvGlue z ≤ 1 := by
      simp only [expNegInvGlue, hz, ↓reduceIte]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (inv_nonneg.mpr hz'.le))
    rw [abs_of_nonneg (transform.nonneg _), abs_of_pos hz']
    exact (mul_le_mul_of_nonneg_left he hz'.le).trans_eq (mul_one z)

/-- Both moving values influence drive through their bounded squares. -/
def drive (u q : ℝ) (v : Fin 2 → Unit → ℝ) : ℝ :=
  (u / (1 + u) + q) * (1 + (1 / 4 : ℝ) * ∑ b, (v b ()) ^ 2 / (1 + (v b ()) ^ 2))

/-- The actual surprise gain retains both moving errors. -/
def gain (z : Unit → Fin 2 → ℝ) : ℝ :=
  1 + (1 / 4 : ℝ) * ∑ b, (z () b) ^ 2 / (1 + (z () b) ^ 2)

/-- The two actual native reads; ST13 changes only the action score. -/
def reads : PhysicalNativeReads 1 2 Unit where
  attention := ⟨fun z ↦ z.val.1 + (Real.tanh (z.val.2 0 ()) + Real.tanh (z.val.2 1 ())) / 10,
    by
      simp only [Real.tanh_eq_sinh_div_cosh]
      fun_prop (disch := intro z; exact (Real.cosh_pos _).ne')⟩
  output := ⟨fun z ↦ z.val.2 0 () - z.val.2 1 () / 2, by fun_prop⟩
  outputs := fun _ ↦ true
  awarenessBar := 0
  attentionBar := 1
  actionBar := 0

/-- Source-specific constant-positive independent-innovation candidate.
Positive `ε` is required by its pending admission proof. Each noisy row
has its own source coordinate; D4 traces have zero loading. Merely defining
this object does not establish admission or any claim about its native run. -/
def mind (ε : ℝ) : EquationInstance 1 2 Unit Unit Coord where
  activity := {
    ν := 1
    σ := 1
    g := 1 / 4
    ν_pos := by norm_num
    σ_pos := by norm_num
    g_pos := by norm_num
    g_lt_one := by norm_num }
  transform := transform
  β := 1 / 2
  η := ![1, 2]
  τ := fun _ ↦ 1
  rate := fun _ ↦ 1
  sensed := Finset.univ
  primary := Finset.univ
  drive := drive
  residue := fun r ↦ r () / (1 + r ())
  presence := fun r ↦ r () / (1 + r ())
  delivery := fun u _ ↦ u ⟨0, by simp⟩
  response := fun δ _ ↦ δ 0
  gain := gain
  reads := reads
  -- IV's pulse width/refractory time is one; V's refractory time is two.
  pause := fun focus ↦ if focus then 1 else 2
  amplitude := fun _ c j ↦ match c with
    | .inr (.inr (.inr _)) => 0
    | _ => if j = c then ε else 0

end
end MindFormal.UnconfinedLearning
