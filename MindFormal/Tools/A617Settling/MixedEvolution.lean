import MindFormal.Tools.A617Settling.SemigroupMixtures
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! The mixed transition acts on complete entering distributions and commutes with elapsed time. -/
namespace MindFormal.A617Settling.SemigroupMixtures
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
variable {X : Type*} [MeasurableSpace X]

def measureOrbit (K : Kernel (ℝ≥0 × X) X) (π : Measure X) : Kernel ℝ≥0 X :=
  K ∘ₖ ((Kernel.id : Kernel ℝ≥0 ℝ≥0).prod (Kernel.const _ π))

instance measureOrbit_markov (K : Kernel (ℝ≥0 × X) X) [IsMarkovKernel K]
    (π : Measure X) [IsProbabilityMeasure π] : IsMarkovKernel (measureOrbit K π) :=
  inferInstanceAs (IsMarkovKernel (K ∘ₖ _))

theorem measureOrbit_apply (K : Kernel (ℝ≥0 × X) X) (π : Measure X) [SFinite π] (t : ℝ≥0) :
    measureOrbit K π t = slice K t ∘ₘ π := by
  ext E hE
  rw [measureOrbit, Kernel.comp_apply' _ _ _ hE, Kernel.prod_apply,
    Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
    lintegral_map (K.measurable_coe hE) measurable_prodMk_left,
    Measure.bind_apply hE (slice K t).aemeasurable]
  rfl

theorem mixture_initial (K : Kernel (ℝ≥0 × X) X) [IsMarkovKernel K]
    (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] (π : Measure X) [IsProbabilityMeasure π] :
    mixture K ν ∘ₘ π = measureOrbit K π ∘ₘ ν := by
  ext E hE
  rw [Measure.bind_apply hE (mixture K ν).aemeasurable,
    Measure.bind_apply hE (measureOrbit K π).aemeasurable]
  simp_rw [mixture_apply, Measure.bind_apply hE (orbit K _).aemeasurable,
    measureOrbit_apply, Measure.bind_apply hE (slice K _).aemeasurable]
  change (∫⁻ x, ∫⁻ t, K (t, x) E ∂ν ∂π) = ∫⁻ t, ∫⁻ x, K (t, x) E ∂π ∂ν
  exact lintegral_lintegral_swap (f := fun (x : X) (t : ℝ≥0) ↦ K (t, x) E)
    ((K.measurable_coe hE).comp measurable_swap).aemeasurable

theorem slice_mixture (K : Kernel (ℝ≥0 × X) X) [IsMarkovKernel K]
    (ck : ∀ t u s, K (t + u, s) = slice K u ∘ₘ K (t, s))
    (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] (t : ℝ≥0) :
    slice K t ∘ₖ mixture K ν = mixture K ν ∘ₖ slice K t := by
  ext s : 1
  have hleft : slice K t ∘ₖ orbit K s =
      (orbit K s).comap (fun u ↦ t + u) (measurable_const.add measurable_id) := by
    ext u : 1
    change slice K t ∘ₘ K (u, s) = K (t + u, s)
    rw [add_comm t u]
    exact (ck u t s).symm
  have hr := congrArg (fun κ : Kernel ℝ≥0 X ↦ κ t) (mixture_orbit K ck ν s)
  change mixture K ν ∘ₘ K (t, s) = orbit K s ∘ₘ addition ν t at hr
  change slice K t ∘ₘ mixture K ν s = mixture K ν ∘ₘ K (t, s)
  rw [mixture_apply, Measure.comp_assoc, hleft, hr, addition_apply]
  ext E hE
  rw [Measure.bind_apply hE (Kernel.aemeasurable _),
    Measure.bind_apply hE (orbit K s).aemeasurable,
    lintegral_map ((orbit K s).measurable_coe hE)
      (show Measurable (fun u : ℝ≥0 ↦ t + u) from measurable_const.add measurable_id)]
  rfl

theorem mixture_measureOrbit (K : Kernel (ℝ≥0 × X) X) [IsMarkovKernel K]
    (ck : ∀ t u s, K (t + u, s) = slice K u ∘ₘ K (t, s))
    (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] (π : Measure X) [IsProbabilityMeasure π] :
    mixture K ν ∘ₖ measureOrbit K π = measureOrbit K π ∘ₖ addition ν := by
  ext t E hE
  rw [Kernel.comp_apply, measureOrbit_apply, Measure.comp_assoc,
    Measure.bind_apply hE (Kernel.aemeasurable _), Kernel.comp_apply,
    addition_apply, Measure.bind_apply hE (measureOrbit K π).aemeasurable,
    lintegral_map ((measureOrbit K π).measurable_coe hE)
      (show Measurable (fun u : ℝ≥0 ↦ t + u) from measurable_const.add measurable_id)]
  have hr (x : X) : (mixture K ν ∘ₖ slice K t) x = orbit K x ∘ₘ addition ν t :=
    congrArg (fun κ : Kernel ℝ≥0 X ↦ κ t) (mixture_orbit K ck ν x)
  simp_rw [hr, addition_apply, Measure.bind_apply hE (orbit K _).aemeasurable,
    lintegral_map ((orbit K _).measurable_coe hE)
      (show Measurable (fun u : ℝ≥0 ↦ t + u) from measurable_const.add measurable_id),
    measureOrbit_apply, Measure.bind_apply hE (slice K _).aemeasurable]
  change (∫⁻ x, ∫⁻ u, K (t + u, x) E ∂ν ∂π) = ∫⁻ u, ∫⁻ x, K (t + u, x) E ∂π ∂ν
  exact lintegral_lintegral_swap (f := fun (x : X) (u : ℝ≥0) ↦ K (t + u, x) E)
    ((K.measurable_coe hE).comp
      ((measurable_const.add measurable_snd).prodMk measurable_fst)).aemeasurable

end
end MindFormal.A617Settling.SemigroupMixtures
