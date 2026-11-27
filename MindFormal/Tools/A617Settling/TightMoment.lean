import Mathlib.MeasureTheory.Measure.TightNormed
import Mathlib.MeasureTheory.Integral.Bochner.Basic
set_option linter.style.header false

/-! A second-moment criterion for tightness on a proper metric state space. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {E : Type*} [MetricSpace E] [ProperSpace E] [MeasurableSpace E]

/-- A uniform distance second moment controls the mass outside a compact ball. -/
theorem tight_of_second_moments (S : Set (Measure E)) (base : E) {C : ℝ} (hC : 0 ≤ C)
    (hp : ∀ μ ∈ S, IsProbabilityMeasure μ)
    (hi : ∀ μ ∈ S, Integrable (fun z ↦ dist z base ^ 2) μ)
    (hb : ∀ μ ∈ S, (∫ z, dist z base ^ 2 ∂μ) ≤ C) : IsTightMeasureSet S := by
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hε
  have hd : (0 : ℝ) < δ := by exact_mod_cast hδ
  let R : ℝ := Real.sqrt (C / δ) + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hsq : C ≤ δ * R ^ 2 := by
    have hr := Real.sq_sqrt (div_nonneg hC hd.le)
    have hh := Real.sqrt_nonneg (C / δ)
    have he : (δ : ℝ) * (C / δ) = C := mul_div_cancel₀ _ hd.ne'
    dsimp only [R]
    nlinarith
  refine ⟨Metric.closedBall base R, isCompact_closedBall _ _, fun μ hμ ↦ ?_⟩
  let := hp μ hμ
  have hmark := mul_meas_ge_le_integral_of_nonneg
    (μ := μ) (ae_of_all _ fun z ↦ sq_nonneg (dist z base)) (hi μ hμ) (R ^ 2)
  have hsub : (Metric.closedBall base R)ᶜ ⊆ {z : E | R ^ 2 ≤ dist z base ^ 2} := by
    intro z hz
    have hz' : R < dist z base := by simpa only [mem_compl_iff, Metric.mem_closedBall,
      not_le, dist_comm] using hz
    change R ^ 2 ≤ dist z base ^ 2
    nlinarith only [hz', dist_nonneg (x := z) (y := base), hR]
  have hm : μ.real (Metric.closedBall base R)ᶜ ≤
      μ.real {z : E | R ^ 2 ≤ dist z base ^ 2} := measureReal_mono hsub
  have hbound : μ.real (Metric.closedBall base R)ᶜ ≤ δ := by
    have hn := mul_le_mul_of_nonneg_left hm (sq_nonneg R)
    have hh := hb μ hμ
    nlinarith only [hn, hmark, hh, hsq, sq_pos_of_pos hR]
  have hbound' : μ (Metric.closedBall base R)ᶜ ≤ (δ : ℝ≥0∞) := by
    apply (ENNReal.toReal_le_toReal (measure_ne_top μ _) ENNReal.coe_ne_top).mp
    simpa only [Measure.real, ENNReal.coe_toReal] using hbound
  exact hbound'.trans hδε.le

end
end MindFormal.A617Settling
