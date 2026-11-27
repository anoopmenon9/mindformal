import MindFormal.Tools.ItoFiltration
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option linter.style.header false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory
open MathFin.ItoIntegralL2 (timeMeasure measurableEmbedding_nnrealCoe)
open scoped NNReal

/-- A changed time comparison is confined to the closed interval between
the two endpoints, including either convention at the endpoints. -/
theorem comparisons_eq_off_uIcc {a b t : ℝ} (ht : t ∉ uIcc a b) :
    (a < t ↔ b < t) ∧ (t ≤ a ↔ t ≤ b) := by
  have h : (a < t ↔ b < t) := by
    constructor
    · intro hat
      by_contra hbt
      exact ht (mem_uIcc_of_le hat.le (le_of_not_gt hbt))
    · intro hbt
      by_contra hat
      exact ht (mem_uIcc_of_ge hbt.le (le_of_not_gt hat))
  exact ⟨h,by simpa only [not_lt] using not_congr h⟩

/-- The time measure of an endpoint-change interval, restricted to a
native finite horizon, is at most the endpoint displacement. -/
theorem time_window_mass (a b : ℝ) (H : ℝ≥0) :
    timeMeasure.real (((↑) : ℝ≥0 → ℝ) ⁻¹' uIcc a b ∩ Ioc 0 H) ≤ |b-a| := by
  have hm : timeMeasure (((↑) : ℝ≥0 → ℝ) ⁻¹' uIcc a b ∩ Ioc 0 H) ≤
      volume (uIcc a b) := by
    rw [timeMeasure,measurableEmbedding_nnrealCoe.comap_apply]
    apply measure_mono
    rintro x ⟨t,ht,rfl⟩
    exact ht.1
  have hb : volume (uIcc a b) ≠ ⊤ := by
    rw [Real.volume_interval]
    exact ENNReal.ofReal_ne_top
  have h := ENNReal.toReal_mono hb hm
  simpa only [← measureReal_def,Real.volume_real_interval] using h

end
end MindFormal.A695LearningValue
