import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
set_option linter.style.header false

namespace MindFormal.CompanionNativeSupport
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal

/-- A continuous family of continuous measure-preserving source maps
transports every integrable measurable observation continuously in probability.
The observation itself need not be continuous. This includes native hitting
time and full compact-state reads once bound to their measurable source map. -/
theorem measurable_transport_limit
    {X Y A E : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [R1Space X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [R1Space Y]
    [NormedAddCommGroup E]
    (μ : Measure X) (ν : Measure Y)
    [μ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure ν]
    (f : Y → E) (hf : MemLp f 1 ν)
    {l : Filter A} {T : A → C(X, Y)} {T₀ : C(X, Y)}
    (hT : Tendsto T l (𝓝 T₀))
    (hmp : ∀ a, MeasurePreserving (T a) μ ν)
    (hmp₀ : MeasurePreserving T₀ μ ν) :
    TendstoInMeasure μ (fun a x ↦ f (T a x)) l (fun x ↦ f (T₀ x)) := by
  have hh := Filter.Tendsto.compMeasurePreservingLp
    (f := fun _ : A ↦ hf.toLp f) (f₀ := hf.toLp f)
    tendsto_const_nhds hT hmp hmp₀ (by simp : (1 : ℝ≥0∞) ≠ ∞)
  have hc (S : C(X, Y)) (hS : MeasurePreserving S μ ν) :
      (Lp.compMeasurePreserving S hS (hf.toLp f) : X → E) =ᵐ[μ] fun x ↦ f (S x) := by
    exact (Lp.coeFn_compMeasurePreserving (hf.toLp f) hS).trans
      (hS.quasiMeasurePreserving.ae hf.coeFn_toLp)
  exact (tendstoInMeasure_of_tendsto_Lp hh).congr
    (fun a ↦ hc (T a) (hmp a)) (hc T₀ hmp₀)

/-- Transfer convergence in probability from a source-path distribution
back to its original realization, without replacing the probability space. -/
theorem pullback_tendstoInMeasure
    {Ω X A E : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure Ω) (S : Ω → X) (hS : Measurable S)
    {l : Filter A} {f : A → X → E} {g : X → E}
    (hf : ∀ a, Measurable (f a)) (hg : Measurable g)
    (hh : TendstoInMeasure (μ.map S) f l g) :
    TendstoInMeasure μ (fun a ω ↦ f a (S ω)) l (fun ω ↦ g (S ω)) := by
  intro ε hε
  convert hh ε hε using 1
  funext a
  exact (Measure.map_apply hS
    (measurableSet_le measurable_const ((hf a).edist hg))).symm

end
end MindFormal.CompanionNativeSupport
