import Mathlib
set_option linter.style.header false

namespace MindFormal.PolicyTests
noncomputable section
open Set MeasureTheory Filter

/-- Complete-record prediction in total variation controls every nonnegative
bounded payoff with constant U, rather than the two-sided 2U constant. -/
theorem record_payoff {R : Type*} [MeasurableSpace R]
    (μ ν : Measure R) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (u : R → ℝ) (hu : Measurable u) {U ε : ℝ} (hU : 0 ≤ U)
    (hb : ∀ r, u r ∈ Icc 0 U)
    (htv : ∀ A, MeasurableSet A → |μ.real A - ν.real A| ≤ ε) :
    |(∫ r, u r ∂μ) - ∫ r, u r ∂ν| ≤ U * ε := by
  have hi (ρ : Measure R) [IsProbabilityMeasure ρ] : Integrable u ρ := by
    apply Integrable.mono' (integrable_const U) hu.aestronglyMeasurable
    exact Eventually.of_forall fun r ↦ by
      simpa [Real.norm_eq_abs, abs_of_nonneg (hb r).1] using (hb r).2
  have tail (ρ : Measure R) [IsProbabilityMeasure ρ] :
      Antitone (fun t : ℝ ↦ ρ.real {r | t ≤ u r}) := by
    intro t s hts
    exact measureReal_mono (fun r hr ↦ hts.trans hr)
  have ti (ρ : Measure R) [IsProbabilityMeasure ρ] :
      IntegrableOn (fun t : ℝ ↦ ρ.real {r | t ≤ u r}) (Ioc 0 U) := by
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hU).mp (tail ρ).intervalIntegrable
  rw [(hi μ).integral_eq_integral_Ioc_meas_le
      (Eventually.of_forall fun r ↦ (hb r).1) (Eventually.of_forall fun r ↦ (hb r).2),
    (hi ν).integral_eq_integral_Ioc_meas_le
      (Eventually.of_forall fun r ↦ (hb r).1) (Eventually.of_forall fun r ↦ (hb r).2),
    ← integral_sub (ti μ) (ti ν)]
  calc
    _ ≤ ∫ t in Ioc 0 U, |μ.real {r | t ≤ u r} - ν.real {r | t ≤ u r}| :=
      abs_integral_le_integral_abs
    _ ≤ ∫ _t in Ioc 0 U, ε := integral_mono_ae ((ti μ).sub (ti ν)).abs
      continuous_const.integrableOn_Ioc
      (Eventually.of_forall fun t ↦ htv _ (measurableSet_le measurable_const hu))
    _ = U * ε := by simp [hU, sub_zero]

end
end MindFormal.PolicyTests
