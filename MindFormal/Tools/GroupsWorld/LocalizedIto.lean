import MindFormal.Tools.GroupsWorld.FiniteRowIto
import MindFormal.Tools.GroupsWorld.CompactGradient
import MindFormal.Tools.GroupsWorld.StateRowLocalization
import MindFormal.Tools.GroupsWorld.StoppedFiniteVariation
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! Localized finite-state C² Itô. State exits and time-zero entering-state
events supply all derivative bounds. The original loading is restricted
on the same ground; no derivative-energy hypothesis is granted. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open ItoFiltration

variable {Ω I : Type*} [mΩ : MeasurableSpace Ω] [Fintype I]
  {ℱ : Filtration ℝ≥0 mΩ}

theorem localizedFiniteVariation_adapted {X : ℝ≥0 → Ω → I → ℝ}
    (ha : StronglyAdapted ℱ X) (hc : ∀ ω, Continuous fun s ↦ X s ω)
    (A : I → ℝ≥0 → Ω → ℝ) (hAa : ∀ i, StronglyAdapted ℱ (A i))
    (hAc : ∀ i ω, Continuous fun s ↦ A i s ω) (R : ℝ≥0) (i : I) :
    StronglyAdapted ℱ (localizedFiniteVariation X R A i) := by
  have hs := (hAa i).stoppedProcess (hAc i) (isStoppingTime_exitTime ha hc R)
  intro s
  exact (hs s).indicator (ℱ.mono bot_le _ (measurableSet_stateInitialBall ha R))

omit mΩ in
theorem localizedFiniteVariation_continuous {X : ℝ≥0 → Ω → I → ℝ}
    (A : I → ℝ≥0 → Ω → ℝ) (hAc : ∀ i ω, Continuous fun s ↦ A i s ω)
    (R : ℝ≥0) (i : I) (ω : Ω) :
    Continuous fun s ↦ localizedFiniteVariation X R A i s ω := by
  by_cases hω : ω ∈ stateInitialBall X R
  · simpa only [localizedFiniteVariation, indicator_of_mem hω] using
      continuous_stopped_path (A i) (exitTime X R) ω (hAc i ω)
  · simpa only [localizedFiniteVariation, indicator_of_notMem hω] using
      (continuous_const : Continuous fun _ : ℝ≥0 ↦ (0 : ℝ))

omit mΩ in
theorem localizedFiniteVariation_bv {X : ℝ≥0 → Ω → I → ℝ}
    (A : I → ℝ≥0 → Ω → ℝ) (T R : ℝ≥0) (i : I) (ω : Ω)
    (hv : BoundedVariationOn (fun s ↦ A i s ω) (Icc 0 T)) :
    BoundedVariationOn (fun s ↦ localizedFiniteVariation X R A i s ω) (Icc 0 T) := by
  by_cases hω : ω ∈ stateInitialBall X R
  · simpa only [localizedFiniteVariation, indicator_of_mem hω] using
      boundedVariationOn_stopped (A i) (exitTime X R) T ω hv
  · simpa only [localizedFiniteVariation, indicator_of_notMem hω] using
      boundedVariationOn_const_real (D := ℝ≥0) 0 (Icc 0 T)

variable {J : Type*} [DecidableEq I] {μ : Measure Ω} [IsProbabilityMeasure μ] [Countable J]
  {B : J → ℝ≥0 → Ω → ℝ}

theorem localizedRowIto (hB : BrownianFiltration μ ℱ B)
    {F : (I → ℝ) → ℝ} (hF : ContDiff ℝ 2 F)
    (T : ℝ≥0) (f : I → OriginalRow ℱ μ T J) (c : Ω → I → ℝ)
    (A : I → ℝ≥0 → Ω → ℝ) (X : ℝ≥0 → Ω → I → ℝ)
    (ha : StronglyAdapted ℱ X) (hc : ∀ ω, Continuous fun s ↦ X s ω)
    (hX : ∀ᵐ ω ∂μ, ∀ s i, X s ω i = c ω i + A i s ω + rowCont hB T (f i) s ω)
    (hcm : Measurable c) (hAa : ∀ i, StronglyAdapted ℱ (A i))
    (hAc : ∀ i ω, Continuous fun s ↦ A i s ω)
    (hAv : ∀ i, ∀ᵐ ω ∂μ, BoundedVariationOn (fun s ↦ A i s ω) (Icc 0 T)) (R : ℝ≥0) :
    ∃ C : ℝ, ∃ hC : ∀ i s ω, |stateFirst F (stateLocalization X R s ω) i| ≤ C,
      ∀ᵐ ω ∂μ, F (stateLocalization X R T ω) - F (stateLocalization X R 0 ω) =
        finiteStieltjes F (fun s ↦ stateLocalization X R s ω)
          (fun s i ↦ localizedFiniteVariation X R A i s ω) T +
            finiteStochasticTerm hB T hF (stateLocalization_predictable ha hc R) hC
              (fun i ↦ stateLocalizedRow T X ha hc R (f i)) ω +
                (1 / 2 : ℝ) * finiteCovarianceTerm F T
                  (fun i ↦ stateLocalizedRow T X ha hc R (f i)) (stateLocalization X R) ω := by
  obtain ⟨C, _, hC⟩ := exists_stateGradient_bound hF R
  have hbound : ∀ i s ω, |stateFirst F (stateLocalization X R s ω) i| ≤ C :=
    fun i s ω ↦ hC _ (stateLocalization_norm_le hc R s ω) i
  refine ⟨C, hbound, ?_⟩
  apply finiteRowIto_boundedGradient hB hF T
    (fun i ↦ stateLocalizedRow T X ha hc R (f i)) (localizedInitial X R c)
    (localizedFiniteVariation X R A) (stateLocalization X R)
    (stateLocalization_decomposition hB T f c A X ha hc hX R)
    (hcm.indicator ((ℱ.le 0) _ (measurableSet_stateInitialBall ha R)))
    (fun i s ↦ ((localizedFiniteVariation_adapted ha hc A hAa hAc R i s).mono
      (ℱ.le s)).measurable)
    (fun i ↦ .of_forall fun ω ↦ (localizedFiniteVariation_continuous A hAc R i ω).continuousOn)
    (fun i ↦ (hAv i).mono fun ω hω ↦ localizedFiniteVariation_bv A T R i ω hω)
    (stateLocalization_predictable ha hc R)
    (.of_forall (stateLocalization_continuous hc R)) hbound

end
end MindFormal.GroupsWorld
