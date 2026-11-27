import MindFormal.Tools.A617Settling.MixedEvolution
import MindFormal.Tools.A617Settling.ExponentialFixed
import MindFormal.Tools.A617Settling.ExponentialTranslation
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! An invariant probability of the actual exponential resolvent is invariant
at every native time. -/
namespace MindFormal.A617Settling.SemigroupMixtures
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal BoundedContinuousFunction
variable {X : Type*} [MeasurableSpace X]

theorem measureOrbit_fixed (K : Kernel (ℝ≥0 × X) X) [IsMarkovKernel K]
    (ck : ∀ t u s, K (t + u, s) = slice K u ∘ₘ K (t, s))
    (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] (π : Measure X) [IsProbabilityMeasure π]
    (hi : mixture K ν ∘ₘ π = π) (t : ℝ≥0) :
    measureOrbit K π t = measureOrbit K π ∘ₘ addition ν t := by
  have he : (mixture K ν ∘ₖ measureOrbit K π) t = measureOrbit K π t := by
    change mixture K ν ∘ₘ measureOrbit K π t = _
    rw [measureOrbit_apply, Measure.comp_assoc, ← slice_mixture K ck ν t,
      ← Measure.comp_assoc, hi]
  rw [mixture_measureOrbit K ck ν π] at he
  exact he.symm

theorem integral_comp_markov {I : Type*} [MeasurableSpace I]
    [TopologicalSpace X] [BorelSpace X] (κ : Kernel I X) [IsMarkovKernel κ]
    (μ : Measure I) [IsProbabilityMeasure μ] (f : X →ᵇ ℝ) :
    ∫ x, f x ∂(κ ∘ₘ μ) = ∫ i, ∫ x, f x ∂κ i ∂μ := by
  rw [Measure.comp_eq_comp_const_apply]
  exact Kernel.integral_comp (f.integrable _)

theorem invariant_all_times [MetricSpace X] [BorelSpace X]
    (K : Kernel (ℝ≥0 × X) X) [IsMarkovKernel K]
    (ck : ∀ t u s, K (t + u, s) = slice K u ∘ₘ K (t, s))
    (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
    (hν : ν = (expMeasure 1).map Real.toNNReal)
    (π : Measure X) [IsProbabilityMeasure π] (hi : mixture K ν ∘ₘ π = π) :
    ∀ t, slice K t ∘ₘ π = π := by
  intro t
  let L := measureOrbit K π
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  let j : ℝ≥0 → ℝ := fun u ↦ ∫ x, f x ∂L u
  let h : ℝ → ℝ := fun u ↦ j u.toNNReal
  have hj : StronglyMeasurable j := f.continuous.measurable.stronglyMeasurable.integral_kernel
  have hm : Measurable h := hj.measurable.comp measurable_real_toNNReal
  have hb (u : ℝ) (_ : 0 ≤ u) : ‖h u‖ ≤ ‖f‖ := f.norm_integral_le_norm _
  have he (u : ℝ) (hu : 0 ≤ u) : h u = ∫ v, h (u+v) ∂expMeasure 1 := by
    have hh := measureOrbit_fixed K ck ν π hi u.toNNReal
    change L u.toNNReal = L ∘ₘ addition ν u.toNNReal at hh
    change (∫ x, f x ∂L u.toNNReal) = _
    rw [hh, integral_comp_markov, addition_apply]
    have ha : Measurable (fun v : ℝ≥0 ↦ u.toNNReal+v) := measurable_const.add measurable_id
    have hja : StronglyMeasurable (fun v : ℝ≥0 ↦ j (u.toNNReal+v)) :=
      hj.comp_measurable ha
    rw [integral_map ha.aemeasurable hj.aestronglyMeasurable, hν,
      integral_map measurable_real_toNNReal.aemeasurable hja.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [unitExp_positive] with v hv
    dsimp only [h]
    rw [Real.toNNReal_add hu hv.le]
  have hc := exp_tail_fixed_constant h hm ‖f‖ hb (fun u hu ↦
    (he u hu).trans (integral_unitExp_translate h u))
  have hjc (u : ℝ≥0) : j u = h 0 := by
    simpa only [h, Real.toNNReal_coe] using hc u u.coe_nonneg
  have hπ : (∫ x, f x ∂π) = h 0 := by
    rw [← hi, mixture_initial, integral_comp_markov]
    change (∫ u, j u ∂ν) = h 0
    simp_rw [hjc]
    simp
  change (∫ x, f x ∂slice K t ∘ₘ π) = ∫ x, f x ∂π
  rw [← measureOrbit_apply]
  exact (hjc t).trans hπ.symm

end
end MindFormal.A617Settling.SemigroupMixtures
