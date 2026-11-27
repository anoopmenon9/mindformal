import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Measure.Portmanteau

set_option linter.style.header false

namespace MindFormal.A640Standards
noncomputable section
open Set MeasureTheory Filter Topology

/-- Complete-record convergence in probability and a null test boundary
give continuity of the test probability. The portmanteau proof pays the
boundary neighborhood separately from its complement. No coefficient
smoothness assumption is substituted for these probabilistic conditions. -/
theorem record_test_probability_continuity
    {Ω R : Type*} [MeasurableSpace Ω] [MetricSpace R] [MeasurableSpace R]
    [BorelSpace R] [SecondCountableTopology R]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (records : ℕ → Ω → R) (limit : Ω → R)
    (hm : ∀ k, Measurable (records k))
    (hc : TendstoInMeasure μ records atTop limit)
    (test : Set R) (ht : MeasurableSet test)
    (boundary : (μ.map limit) (frontier test) = 0) :
    Tendsto (fun k ↦ μ.real ((records k) ⁻¹' test)) atTop
      (nhds (μ.real (limit ⁻¹' test))) := by
  have hd := hc.tendstoInDistribution (fun k ↦ (hm k).aemeasurable)
  have hp := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    hd.tendsto boundary
  have hr := (ENNReal.tendsto_toReal (measure_ne_top (μ.map limit) test)).comp hp
  simpa only [Function.comp_def,MeasureTheory.ProbabilityMeasure.coe_mk,measureReal_def,
    Measure.map_apply (hm _ ) ht,
    Measure.map_apply_of_aemeasurable hd.aemeasurable_limit ht] using hr

end
end MindFormal.A640Standards
