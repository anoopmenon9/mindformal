import MindFormal.Tools.GroupsWorld.LocalizedIto
set_option linter.style.header false
namespace MindFormal.A630MenuSearch
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set GroupsWorld ItoFiltration
open scoped NNReal
variable {Ω I J : Type*} [mΩ : MeasurableSpace Ω] [Fintype I] [DecidableEq I]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [Countable J]
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}

/-- Local Itô without completing the filtration. Reconstruct the FV
process from the already adapted native state and original integral. Its
path equals the supplied FV decomposition almost surely, which derives
measurability without any measurability claim about a null-set patch. -/
theorem native_localized_ito (hB : BrownianFiltration μ ℱ B)
    {F : (I → ℝ) → ℝ} (hF : ContDiff ℝ 2 F)
    (T : ℝ≥0) (f : I → OriginalRow ℱ μ T J) (c : Ω → I → ℝ)
    (A : I → ℝ≥0 → Ω → ℝ) (X : ℝ≥0 → Ω → I → ℝ)
    (ha : StronglyAdapted ℱ X) (hc : ∀ ω, Continuous fun s ↦ X s ω)
    (hX : ∀ᵐ ω ∂μ, ∀ s i, X s ω i = c ω i + A i s ω + rowCont hB T (f i) s ω)
    (hcm : Measurable c) (hAc : ∀ i ω, Continuous fun s ↦ A i s ω)
    (hAv : ∀ i, ∀ᵐ ω ∂μ, BoundedVariationOn (fun s ↦ A i s ω) (Icc 0 T)) (R : ℝ≥0) :
    ∃ C : ℝ, ∃ hC : ∀ i s ω, |stateFirst F (stateLocalization X R s ω) i| ≤ C,
      ∀ᵐ ω ∂μ, F (stateLocalization X R T ω)-F (stateLocalization X R 0 ω) =
        finiteStieltjes F (fun s ↦ stateLocalization X R s ω)
          (fun s i ↦ localizedFiniteVariation X R A i s ω) T+
        finiteStochasticTerm hB T hF (stateLocalization_predictable ha hc R) hC
          (fun i ↦ stateLocalizedRow T X ha hc R (f i)) ω+
        (1/2:ℝ)*finiteCovarianceTerm F T
          (fun i ↦ stateLocalizedRow T X ha hc R (f i)) (stateLocalization X R) ω := by
  obtain ⟨C,_,hC⟩ := exists_stateGradient_bound hF R
  have hbound : ∀ i s ω, |stateFirst F (stateLocalization X R s ω) i| ≤ C :=
    fun i s ω ↦ hC _ (stateLocalization_norm_le hc R s ω) i
  let Y := stateLocalization X R
  let cr := localizedInitial X R c
  let fr := fun i ↦ stateLocalizedRow T X ha hc R (f i)
  let V := fun i s ω ↦ Y s ω i-cr ω i-rowCont hB T (fr i) s ω
  have hcr : Measurable cr :=
    hcm.indicator ((ℱ.le 0) _ (measurableSet_stateInitialBall ha R))
  have he := stateLocalization_decomposition hB T f c A X ha hc hX R
  have hV : ∀ᵐ ω ∂μ, ∀ s i, V i s ω = localizedFiniteVariation X R A i s ω := by
    filter_upwards [he] with ω hω s i
    have hh := hω s i
    change Y s ω i = cr ω i+localizedFiniteVariation X R A i s ω+
      rowCont hB T (fr i) s ω at hh
    dsimp only [V]
    linarith only [hh]
  have hVm i s : Measurable (V i s) := by
    exact (((measurable_pi_apply i).comp
      (((stateLocalization_predictable ha hc R).stronglyAdapted s).mono
        (ℱ.le s)).measurable).sub ((measurable_pi_apply i).comp hcr)).sub
      (((rowCont_adapted hB T (fr i) s).mono (ℱ.le s)).measurable)
  have hVc i : ∀ᵐ ω ∂μ, ContinuousOn (fun s ↦ V i s ω) (Icc 0 T) := by
    filter_upwards [hV] with ω hω
    have hf : (fun s ↦ V i s ω) = fun s ↦ localizedFiniteVariation X R A i s ω :=
      funext fun s ↦ hω s i
    rw [hf]
    exact (localizedFiniteVariation_continuous A hAc R i ω).continuousOn
  have hVv i : ∀ᵐ ω ∂μ, BoundedVariationOn (fun s ↦ V i s ω) (Icc 0 T) := by
    filter_upwards [hV,hAv i] with ω hω hv
    have hf : (fun s ↦ V i s ω) = fun s ↦ localizedFiniteVariation X R A i s ω :=
      funext fun s ↦ hω s i
    rw [hf]
    exact localizedFiniteVariation_bv A T R i ω hv
  have hY : ∀ᵐ ω ∂μ, ∀ s i, Y s ω i = cr ω i+V i s ω+rowCont hB T (fr i) s ω := by
    apply Filter.Eventually.of_forall
    intro ω s i
    dsimp only [V]
    ring
  have hh := finiteRowIto_boundedGradient hB hF T fr cr V Y hY hcr hVm hVc hVv
    (stateLocalization_predictable ha hc R) (.of_forall (stateLocalization_continuous hc R))
    hbound
  refine ⟨C,hbound,?_⟩
  filter_upwards [hh,hV] with ω hω hVω
  have hf : (fun s i ↦ V i s ω) = fun s i ↦ localizedFiniteVariation X R A i s ω :=
    funext fun s ↦ funext fun i ↦ hVω s i
  rw [hf] at hω
  exact hω

end
end MindFormal.A630MenuSearch
