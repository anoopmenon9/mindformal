import MindFormal.Tools.BrownianOccupation.Basic
import MindFormal.Tools.BrownianFiltration
set_option linter.style.header false

/-! Brownian zeros have zero Lebesgue occupation on the entire nonnegative
half-line, on a single event. The proof uses non-atomic one-time Gaussian
laws and Fubini, rather than a separate exceptional event for each horizon. -/

namespace MindFormal.BrownianOccupation
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A measurable continuous Brownian realization has, almost surely, a
Lebesgue-null zero set on the whole nonnegative half-line. Time zero is
removed before invoking the non-atomic Gaussian law. -/
theorem ae_zeroSet_null_of_continuous {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B μ) (hm : ∀ t, Measurable (B t))
    (hc : ∀ ω, Continuous (fun t ↦ B t ω)) :
    ∀ᵐ ω ∂μ, volume (Ici 0 ∩ {t : ℝ | B t.toNNReal ω = 0}) = 0 := by
  let : IsProbabilityMeasure μ := hB.isGaussianProcess.isProbabilityMeasure
  have hj : Measurable (fun p : ℝ × Ω ↦ B p.1.toNNReal p.2) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun ω ↦ (hc ω).comp continuous_real_toNNReal) (fun t ↦ hm t.toNNReal)
  have hs : MeasurableSet {p : ℝ × Ω | ¬ (0 ≤ p.1 ∧ B p.1.toNNReal p.2 = 0)} :=
    ((measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_eq_fun hj measurable_const)).compl
  have ht : ∀ᵐ t ∂(volume : Measure ℝ), ∀ᵐ ω ∂μ,
      ¬ (0 ≤ t ∧ B t.toNNReal ω = 0) := by
    filter_upwards [show ∀ᵐ t ∂(volume : Measure ℝ), t ≠ 0 from ae_iff.mpr (by simp)]
      with t ht
    by_cases h : 0 ≤ t
    · have hv : t.toNNReal ≠ 0 := by
        exact ne_of_gt (Real.toNNReal_pos.mpr (lt_of_le_of_ne h ht.symm))
      let := nullSingletonClass_gaussianReal (μ := 0) hv
      have hn : μ {ω | B t.toNNReal ω = 0} = 0 := by
        simpa using (hB.hasLaw_eval t.toNNReal).measure_eq (p := fun x ↦ x = 0)
          (measurableSet_singleton 0)
      filter_upwards [show ∀ᵐ ω ∂μ, B t.toNNReal ω ≠ 0 from by
        simpa only [ae_iff, not_not] using hn]
        with ω hω using fun hh ↦ hω hh.2
    · exact Filter.Eventually.of_forall fun _ hh ↦ h hh.1
  filter_upwards [(Measure.ae_ae_comm hs).mp ht] with ω hω
  change volume {t : ℝ | 0 ≤ t ∧ B t.toNNReal ω = 0} = 0
  simpa only [ae_iff, not_not] using hω

/-- Every standard real Brownian motion, with its almost-sure continuous
paths, has a null zero set at all nonnegative times simultaneously.
No everywhere-continuous or everywhere-measurable representative is
required of the caller. -/
theorem ae_zeroSet_null {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B μ) :
    ∀ᵐ ω ∂μ, volume (Ici 0 ∩ {t : ℝ | B t.toNNReal ω = 0}) = 0 := by
  have h := ae_zeroSet_null_of_continuous hB.toIsPreBrownianReal.isBrownianReal_mk
    hB.toIsPreBrownianReal.measurable_mk hB.toIsPreBrownianReal.continuous_mk
  filter_upwards [h, hB.mk_ae_forall_eq] with ω hω he
  simpa only [← he] using hω

/-- On a common probability-one event, strict-positive and nonnegative
Brownian occupation agree at every real horizon, including zero. -/
theorem ae_positiveTime_eq_strict {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B μ) :
    ∀ᵐ ω ∂μ, ∀ H : ℝ, positiveTime (fun t ↦ B t.toNNReal ω) H =
      duration {t : ℝ | 0 < B t.toNNReal ω} H := by
  filter_upwards [ae_zeroSet_null hB] with ω hω H
  exact positiveTime_eq_strict hω H

end
end MindFormal.BrownianOccupation
