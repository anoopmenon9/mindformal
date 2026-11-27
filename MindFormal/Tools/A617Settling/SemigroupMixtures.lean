import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureComp
import MindFormal.Tools.A617Settling.AveragedTightness
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Independent time mixtures of a measurable semigroup are observations of that same flow. -/
namespace MindFormal.A617Settling.SemigroupMixtures
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

variable {X : Type*} [MeasurableSpace X]

def slice (K : Kernel (ℝ≥0 × X) X) (t : ℝ≥0) : Kernel X X :=
  K.comap (fun x ↦ (t,x)) measurable_prodMk_left

def orbit (K : Kernel (ℝ≥0 × X) X) (s : X) : Kernel ℝ≥0 X :=
  K.comap (fun t ↦ (t, s)) measurable_prodMk_right

def mixture (K : Kernel (ℝ≥0 × X) X) (ν : Measure ℝ≥0) : Kernel X X :=
  K ∘ₖ ((Kernel.const X ν).prod Kernel.id)

def addition (ν : Measure ℝ≥0) : Kernel ℝ≥0 ℝ≥0 :=
  ((Kernel.id : Kernel ℝ≥0 ℝ≥0).prod (Kernel.const _ ν)).map (fun p ↦ p.1+p.2)

instance slice_markov (K : Kernel (ℝ≥0 × X) X) [IsMarkovKernel K] (t : ℝ≥0) :
    IsMarkovKernel (slice K t) := inferInstanceAs (IsMarkovKernel (K.comap _ _))
instance orbit_markov (K : Kernel (ℝ≥0 × X) X) [IsMarkovKernel K] (s : X) :
    IsMarkovKernel (orbit K s) := inferInstanceAs (IsMarkovKernel (K.comap _ _))
instance mixture_markov (K : Kernel (ℝ≥0 × X) X) [IsMarkovKernel K]
    (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] : IsMarkovKernel (mixture K ν) :=
  inferInstanceAs (IsMarkovKernel (K ∘ₖ _))
instance addition_markov (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] :
    IsMarkovKernel (addition ν) := Kernel.IsMarkovKernel.map _ (measurable_fst.add measurable_snd)

theorem mixture_apply (K : Kernel (ℝ≥0 × X) X) (ν : Measure ℝ≥0) [SFinite ν] (s : X) :
    mixture K ν s = orbit K s ∘ₘ ν := by
  ext E hE
  rw [mixture, Kernel.comp_apply' _ _ _ hE, Kernel.prod_apply,
    Kernel.const_apply, Kernel.id_apply, Measure.prod_dirac,
    lintegral_map (K.measurable_coe hE) measurable_prodMk_right,
    Measure.bind_apply hE (orbit K s).aemeasurable]
  rfl

theorem addition_apply (ν : Measure ℝ≥0) [SFinite ν] (t : ℝ≥0) :
    addition ν t = ν.map (fun u ↦ t+u) := by
  have ha : Measurable (fun p : ℝ≥0 × ℝ≥0 ↦ p.1+p.2) := measurable_fst.add measurable_snd
  rw [addition, Kernel.map_apply _ ha,
    Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map ha measurable_prodMk_left]
  rfl

theorem mixture_orbit (K : Kernel (ℝ≥0 × X) X) [IsMarkovKernel K]
    (ck : ∀ t u s, K (t + u, s) = slice K u ∘ₘ K (t, s))
    (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] (s : X) :
    mixture K ν ∘ₖ orbit K s = orbit K s ∘ₖ addition ν := by
  ext t E hE
  have ha : Measurable (fun u : ℝ≥0 ↦ t+u) := measurable_const.add measurable_id
  rw [Kernel.comp_apply' _ _ _ hE, Kernel.comp_apply, addition_apply,
    Measure.bind_apply hE (orbit K s).aemeasurable,
    lintegral_map ((orbit K s).measurable_coe hE) ha]
  simp_rw [mixture_apply, Measure.bind_apply hE (orbit K _).aemeasurable]
  change (∫⁻ x, ∫⁻ u, K (u, x) E ∂ν ∂K (t, s)) = ∫⁻ u, K (t + u, s) E ∂ν
  rw [lintegral_lintegral_swap (μ := K (t, s)) (ν := ν)
    (f := fun (x : X) (u : ℝ≥0) ↦ K (u, x) E)
    ((K.measurable_coe hE).comp measurable_swap).aemeasurable]
  apply lintegral_congr
  intro u
  rw [ck, Measure.bind_apply hE (slice K u).aemeasurable]
  rfl

theorem iterates_are_mixtures (K : Kernel (ℝ≥0 × X) X) [IsMarkovKernel K]
    (ck : ∀ t u s, K (t + u, s) = slice K u ∘ₘ K (t, s))
    (ν : ProbabilityMeasure ℝ≥0) (s : X) (n : ℕ) :
    (((FellerInvariant.step (mixture K ν))^[n]
      ⟨orbit K s ∘ₘ ν, inferInstance⟩ : ProbabilityMeasure X) : Measure X) =
      orbit K s ∘ₘ (((FellerInvariant.step (addition ν))^[n] ν :
        ProbabilityMeasure ℝ≥0) : Measure ℝ≥0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    change mixture K ν ∘ₘ _ = orbit K s ∘ₘ (addition ν ∘ₘ _)
    rw [ih, Measure.comp_assoc, mixture_orbit K ck ν s, ← Measure.comp_assoc]

theorem averages_tight [TopologicalSpace X] [T2Space X] [BorelSpace X]
    (K : Kernel (ℝ≥0 × X) X) [IsMarkovKernel K]
    (ck : ∀ t u s, K (t + u, s) = slice K u ∘ₘ K (t, s))
    (ν : ProbabilityMeasure ℝ≥0) (s : X)
    (ht : IsTightMeasureSet (range (orbit K s))) :
    IsTightMeasureSet {η : Measure X | ∃ n, η =
      (FellerInvariant.average (mixture K ν) ⟨orbit K s ∘ₘ ν, inferInstance⟩ n : Measure X)} := by
  apply tight_cesaro
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  obtain ⟨C, hC, hb⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    (tight_kernel_mixtures (orbit K s) ht) ε hε
  refine ⟨C, hC, ?_⟩
  rintro η ⟨n,rfl⟩
  exact hb _ ⟨(FellerInvariant.step (addition ν))^[n] ν, iterates_are_mixtures K ck ν s n⟩

end
end MindFormal.A617Settling.SemigroupMixtures
