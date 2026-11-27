import MindFormal.Tools.BrownianOccupation.ZeroSet
import MindFormal.Tools.BrownianOccupation.Windows
set_option linter.style.header false

/-! Occupation observables on an arbitrary Brownian realization are
almost-everywhere measurable. A continuous measurable modification is
used internally and removed by simultaneous path equality. -/

namespace MindFormal.BrownianOccupation
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Fixed-horizon nonnegative occupation is an a.e. measurable random
variable for every Brownian realization, without an extra choice of
everywhere-continuous paths in the theorem's hypotheses. -/
theorem aemeasurable_positiveTime {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B μ) (H : ℝ) :
    AEMeasurable (fun ω ↦ positiveTime (fun t ↦ B t.toNNReal ω) H) μ := by
  let Y := hB.toIsPreBrownianReal.mk B
  have hj : Measurable (fun p : ℝ × Ω ↦ Y p.1.toNNReal p.2) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun ω ↦ (hB.toIsPreBrownianReal.continuous_mk ω).comp continuous_real_toNNReal)
      (fun t ↦ hB.toIsPreBrownianReal.measurable_mk t.toNNReal)
  have hm : Measurable (fun ω ↦ positiveTime (fun t ↦ Y t.toNNReal ω) H) :=
    measurable_positiveTime (hj.comp measurable_swap) H
  apply hm.aemeasurable.congr
  filter_upwards [hB.mk_ae_forall_eq] with ω hω
  simp only [Y, hω]

/-- The preceding-zero occupation is a.e. measurable on any Brownian
realization, including at the truncated initial window. -/
theorem aemeasurable_zeroTime {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B μ) (θ H : ℝ) :
    AEMeasurable (fun ω ↦ zeroTime (fun t ↦ B t.toNNReal ω) θ H) μ := by
  have hm := measurable_zeroTime hB.toIsPreBrownianReal.measurable_mk
    hB.toIsPreBrownianReal.continuous_mk θ H
  apply hm.aemeasurable.congr
  filter_upwards [hB.mk_ae_forall_eq] with ω hω
  simp only [← hω]

/-- Continuity, zero start and the entire null zero set hold on a
single probability-one event. No horizon-dependent event is selected. -/
theorem ae_path_properties {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B μ) :
    ∀ᵐ ω ∂μ, Continuous (fun t ↦ B t ω) ∧ B 0 ω = 0 ∧
      volume (Ici 0 ∩ {t : ℝ | B t.toNNReal ω = 0}) = 0 := by
  filter_upwards [hB.cont, hB.eval_zero_ae_eq_zero, ae_zeroSet_null hB] with ω hc h0 hz
  exact ⟨hc, h0, hz⟩

end
end MindFormal.BrownianOccupation
