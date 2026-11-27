import MindFormal.Tools.BrownianFiltration
import MathFin.Foundations.CommonFiltrationWeightedQV
set_option linter.style.header false

/-! Weighted quadratic variation using the ground's full information, including its other
sources and entering state. The weight need not be measurable in one source's natural filtration.
This is an ingredient of the change-of-variables formula; it is not yet the variation of a
state-dependent stochastic integral or a reflected coordinate. -/

namespace MindFormal.BrownianFiltration
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
open MathFin.QuadraticVariationL2 (unifPart)

/-- Bounded common-filtration adapted weights, continuous almost surely on the working
horizon, give the usual weighted quadratic-variation limit in L² for every ground source. -/
theorem tendsto_weighted_source_qv {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}
    (hB : BrownianFiltration μ ℱ B) (j : J)
    {w : ℝ≥0 → Ω → ℝ} (hw : ∀ s, Measurable[ℱ s] (w s))
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ s ω, |w s ω| ≤ C) (T : ℝ≥0)
    (hc : ∀ᵐ ω ∂μ, ContinuousOn (fun s ↦ w s ω) (Set.Icc 0 T)) :
    Tendsto (fun n : ℕ ↦ ∫ ω,
      (∑ k ∈ Finset.range n, w (unifPart T n k) ω *
        (B j (unifPart T n (k + 1)) ω - B j (unifPart T n k) ω) ^ 2 -
        ∫ s in Set.Ioc 0 T, w s ω ∂MathFin.ItoIntegralL2.timeMeasure) ^ 2 ∂μ)
      atTop (𝓝 0) :=
  MathFin.CommonFiltration.tendsto_weighted_qv_process_of_ae_continuous
    (hB.brownian j).toIsPreBrownianReal (hB.measurable j) (fun t ↦ (hB.adapted j t).measurable)
    (fun {_ _} hst {_} hχ ↦ hB.indepFun_increment j hst hχ) hw hC hb T hc

end
end MindFormal.BrownianFiltration
