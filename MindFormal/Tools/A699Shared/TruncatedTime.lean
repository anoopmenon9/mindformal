import MindFormal.Tools.A699Shared.QuorumClock
import Mathlib.MeasureTheory.Integral.Layercake
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

/-- Layer cake for a possibly infinite waiting time capped at a finite
horizon. No almost-sure finiteness or unrestricted mean is presumed. -/
theorem truncated_mean_eq_survival {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (τ : Ω → ℝ≥0∞) (hm : Measurable τ) (H : ℝ≥0) :
    (∫⁻ ω, min (τ ω) H ∂μ) =
      ∫⁻ t in Ioo (0 : ℝ) H, μ {ω | ENNReal.ofReal t < τ ω} := by
  let f := fun ω ↦ (min (τ ω) H).toReal
  have hfin (ω : Ω) : min (τ ω) (H : ℝ≥0∞) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _)
  have hf : Measurable f := (hm.min measurable_const).ennreal_toReal
  have hl := lintegral_eq_lintegral_meas_lt μ
    (Eventually.of_forall (fun ω ↦ ENNReal.toReal_nonneg : ∀ ω, 0 ≤ f ω)) hf.aemeasurable
  have he (t : ℝ) (ht : 0 < t) : μ {ω | t < f ω} =
      (Iio (H : ℝ)).indicator (fun t ↦ μ {ω | ENNReal.ofReal t < τ ω}) t := by
    have heq (ω : Ω) : t < f ω ↔ ENNReal.ofReal t < τ ω ∧ t < H := by
      have hc : ENNReal.ofReal t < (H : ℝ≥0∞) ↔ t < H := by
        rw [← ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top ENNReal.coe_ne_top]
        simp only [ENNReal.toReal_ofReal ht.le, ENNReal.coe_toReal]
      rw [← ENNReal.toReal_ofReal ht.le]
      change (ENNReal.ofReal t).toReal < (min (τ ω) H).toReal ↔ _
      rw [ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (hfin ω), lt_min_iff, hc]
      rw [ENNReal.toReal_ofReal ht.le]
    by_cases h : t < H
    · simp only [heq, indicator_apply, mem_Iio, h, and_true, ite_true]
    · simp only [heq, indicator_apply, mem_Iio, h, and_false, ofPred_false,
        measure_empty, ite_false]
  calc
    _ = ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ := by
      apply lintegral_congr
      intro ω
      exact (ENNReal.ofReal_toReal (hfin ω)).symm
    _ = ∫⁻ t in Ioi (0 : ℝ), μ {ω | t < f ω} := hl
    _ = ∫⁻ t in Ioi (0 : ℝ),
        (Iio (H : ℝ)).indicator (fun t ↦ μ {ω | ENNReal.ofReal t < τ ω}) t :=
      setLIntegral_congr_fun measurableSet_Ioi he
    _ = _ := by
      rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
      rw [inter_comm, Ioi_inter_Iio]

/-- Finite-horizon probability enclosures give the printed lower and upper
truncated means by integration. The bounds need not extend past `H`.
Lebesgue nonnegative integrals make this statement valid even before any
regularity of a chosen analytic certificate is established. -/
theorem truncated_mean_bounds {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (τ : Ω → ℝ≥0∞) (hm : Measurable τ)
    (H : ℝ≥0) (lo hi : ℝ → ℝ)
    (hb : ∀ t ∈ Ioo (0 : ℝ) H,
      lo t ≤ μ.real {ω | τ ω ≤ ENNReal.ofReal t} ∧
      μ.real {ω | τ ω ≤ ENNReal.ofReal t} ≤ hi t) :
    (∫⁻ t in Ioo (0 : ℝ) H, ENNReal.ofReal (1 - hi t)) ≤
      (∫⁻ ω, min (τ ω) H ∂μ) ∧
    (∫⁻ ω, min (τ ω) H ∂μ) ≤
      ∫⁻ t in Ioo (0 : ℝ) H, ENNReal.ofReal (1 - lo t) := by
  have he (t : ℝ) : μ {ω | ENNReal.ofReal t < τ ω} =
      ENNReal.ofReal (1 - μ.real {ω | τ ω ≤ ENNReal.ofReal t}) := by
    have hs := measurableSet_le hm (measurable_const (a := ENNReal.ofReal t))
    have hc : {ω | ENNReal.ofReal t < τ ω} = {ω | τ ω ≤ ENNReal.ofReal t}ᶜ := by
      ext ω
      simp
    rw [hc, measure_compl hs (measure_ne_top _ _), measure_univ,
      measureReal_def, ENNReal.ofReal_sub 1 ENNReal.toReal_nonneg,
      ENNReal.ofReal_one, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [truncated_mean_eq_survival τ hm H]
  constructor
  · apply setLIntegral_mono' measurableSet_Ioo
    intro t ht
    rw [he]
    exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (hb t ht).2 1)
  · apply setLIntegral_mono' measurableSet_Ioo
    intro t ht
    rw [he]
    exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (hb t ht).1 1)

end
end MindFormal.A699Shared
