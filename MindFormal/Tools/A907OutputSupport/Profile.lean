import MathFin.Foundations.ItoIntegralL2
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

/-! Deterministic steering profiles: a start ramp and one tent per label.
A rate that is constant on finitely many time intervals integrates to the
stated profile. These are real functions of time only. -/

namespace MindFormal.A907OutputSupport
noncomputable section
open Set MeasureTheory
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal

/-- Clamp to `[0, 1]`. -/
def clamp01 (x : ℝ) : ℝ := max 0 (min 1 x)

theorem clamp01_nonneg (x : ℝ) : 0 ≤ clamp01 x := le_max_left _ _

theorem clamp01_le_one (x : ℝ) : clamp01 x ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem clamp01_of_nonpos {x : ℝ} (hx : x ≤ 0) : clamp01 x = 0 :=
  max_eq_left ((min_le_right _ _).trans hx)

theorem clamp01_of_one_le {x : ℝ} (hx : 1 ≤ x) : clamp01 x = 1 := by
  rw [clamp01, min_eq_left hx, max_eq_right zero_le_one]

/-- A tent rising on `[s, s + ρ]` and falling on `[s + ρ, s + 2ρ]`. -/
def tent (s ρ t : ℝ) : ℝ := clamp01 ((t - s) / ρ) - clamp01 ((t - s - ρ) / ρ)

theorem tent_eq_zero_of_le {s ρ t : ℝ} (hρ : 0 < ρ) (ht : t ≤ s) : tent s ρ t = 0 := by
  rw [tent, clamp01_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hρ.le),
    clamp01_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hρ.le), sub_zero]

theorem tent_eq_zero_of_ge {s ρ t : ℝ} (hρ : 0 < ρ) (ht : s + 2 * ρ ≤ t) :
    tent s ρ t = 0 := by
  rw [tent, clamp01_of_one_le ((one_le_div hρ).mpr (by linarith)),
    clamp01_of_one_le ((one_le_div hρ).mpr (by linarith)), sub_self]

theorem tent_peak {s ρ : ℝ} (hρ : 0 < ρ) : tent s ρ (s + ρ) = 1 := by
  rw [tent, show s + ρ - s = ρ by ring, div_self hρ.ne', clamp01_of_one_le le_rfl,
    show ρ - ρ = 0 by ring, zero_div, clamp01_of_nonpos le_rfl, sub_zero]

theorem tent_nonneg {s ρ t : ℝ} (hρ : 0 < ρ) : 0 ≤ tent s ρ t := by
  rw [tent, sub_nonneg]
  unfold clamp01
  have h : (t - s - ρ) / ρ ≤ (t - s) / ρ := div_le_div_of_nonneg_right (by linarith) hρ.le
  exact max_le_max le_rfl (min_le_min le_rfl h)

theorem tent_le_one {s ρ t : ℝ} : tent s ρ t ≤ 1 := by
  rw [tent]
  linarith [clamp01_le_one ((t - s) / ρ), clamp01_nonneg ((t - s - ρ) / ρ)]

/-- The integral of an interval indicator up to `t`. -/
theorem integral_indicator_Ioc {a b : ℝ≥0} (t : ℝ≥0) :
    (∫ u in Ioc (0 : ℝ≥0) t, (Ioc a b).indicator (fun _ ↦ (1 : ℝ)) u ∂timeMeasure) =
      max 0 (min (t : ℝ) b - a) := by
  rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    setIntegral_const, smul_eq_mul, mul_one, measureReal_def, inter_comm,
    MathFin.ItoIntegralL2.timeMeasure_Ioc_inter, ENNReal.toReal_ofReal']
  rw [NNReal.coe_zero, max_eq_right a.coe_nonneg]
  exact max_comm _ _

theorem clamp_ramp {a ρ t : ℝ} (hρ : 0 < ρ) :
    max 0 (min t (a + ρ) - a) / ρ = clamp01 ((t - a) / ρ) := by
  unfold clamp01
  rcases le_total t a with h | h
  · rw [max_eq_left (by linarith [min_le_left t (a + ρ)]), zero_div,
      max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hρ.le))]
  · rcases le_total t (a + ρ) with h' | h'
    · rw [min_eq_left h', max_eq_right (by linarith),
        min_eq_right ((div_le_one hρ).mpr (by linarith)),
        max_eq_right (div_nonneg (by linarith) hρ.le)]
    · rw [min_eq_right h', show a + ρ - a = ρ by ring, max_eq_right hρ.le, div_self hρ.ne',
        min_eq_left ((one_le_div hρ).mpr (by linarith)), max_eq_right zero_le_one]

end
end MindFormal.A907OutputSupport
