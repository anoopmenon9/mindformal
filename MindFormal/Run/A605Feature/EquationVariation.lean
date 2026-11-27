import MindFormal.Run.A605Feature.Loading
set_option linter.style.header false
set_option linter.unusedFintypeInType false

/-! An adapted continuous version of the finite variation term obtained
from the actual state equation. It needs no completeness augmentation of
the declared joint filtration. Its finite variation and native writer
identification follow from the original equation, rather than a new premise. -/
namespace MindFormal.A605Feature
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld GivenCompleteHistory
open scoped NNReal BigOperators Topology
open ItoFiltration

variable {Ω A J I : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype I]
  [Fintype J] {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : History (A := A) (N := N) (n := n) (V := V) (Λ := Λ) (hB := hB))
  (a b : A) (left : I → Fin (N a)) (right : I → Fin (N b))

variable [DecidableEq I]

/-- Localized native energy identity on the declared filtration. The
finite variation version is obtained from the localized state equation; only
ambient measurability is needed by finite-row Itô. No completion is assumed. -/
theorem equation_local_distance
    (k : ℕ) {H : ℝ≥0} (hH : H ≤ k) (R : ℝ≥0) :
    let X := horizonDifference E a b left right k H
    let A' := horizonVariation E a b left right k H
    ∃ C : ℝ, ∃ hC : ∀ i s ω, |stateFirst energy (stateLocalization X R s ω) i| ≤ C,
      ∀ᵐ ω ∂μ, energy (stateLocalization X R H ω)-energy (stateLocalization X R 0 ω) =
        (∑ i, StieltjesParts.localIntegral H
          (fun s ↦ localizedFiniteVariation X R A' i s ω)
          (fun s ↦ 2*stateLocalization X R s ω i)) +
        finiteStochasticTerm hB H energy_smooth
          (stateLocalization_predictable (horizonDifference_adapted E a b left right k H)
            (horizonDifference_continuous E a b left right k H) R) hC
          (fun i ↦ stateLocalizedRow H X
            (horizonDifference_adapted E a b left right k H)
            (horizonDifference_continuous E a b left right k H) R
            (horizonRows E a b left right k hH i)) ω +
        ∑ i, rowCovPath
          (stateLocalizedRow H X (horizonDifference_adapted E a b left right k H)
            (horizonDifference_continuous E a b left right k H) R
            (horizonRows E a b left right k hH i))
          (stateLocalizedRow H X (horizonDifference_adapted E a b left right k H)
            (horizonDifference_continuous E a b left right k H) R
            (horizonRows E a b left right k hH i)) H ω := by
  dsimp only
  let X := horizonDifference E a b left right k H
  let A' := horizonVariation E a b left right k H
  let ha := horizonDifference_adapted E a b left right k H
  let hc := horizonDifference_continuous E a b left right k H
  let Y := stateLocalization X R
  let f := fun i ↦ stateLocalizedRow H X ha hc R (horizonRows E a b left right k hH i)
  let c := localizedInitial X R (difference E a b left right 0)
  let D := fun i s ω ↦ Y s ω i - c ω i - rowCont hB H (f i) s ω
  have hcm0 : Measurable[ℱ 0] (difference E a b left right 0) := by
    convert (windowDifference_adapted E a b left right k 0).measurable using 1
    funext ω i
    simp only [windowDifference, zero_min]
  have hcm : Measurable c :=
    (hcm0.mono (ℱ.le 0) le_rfl).indicator
      ((ℱ.le 0) _ (measurableSet_stateInitialBall ha R))
  have hpred := stateLocalization_predictable ha hc R
  have hD (i : I) (s : ℝ≥0) : Measurable (D i s) := by
    exact (((continuous_apply i).comp_stronglyMeasurable
      ((hpred.stronglyAdapted s).mono (ℱ.le s))).measurable.sub
        ((measurable_pi_apply i).comp hcm)).sub
          (((rowCont_martingale hB H (f i)).stronglyAdapted s).mono (ℱ.le s)).measurable
  have hdecomp := stateLocalization_decomposition hB H
    (horizonRows E a b left right k hH) (difference E a b left right 0) A' X ha hc
    (horizon_decomposition E a b left right k hH) R
  have hDref : ∀ᵐ ω ∂μ, ∀ s i, D i s ω = localizedFiniteVariation X R A' i s ω := by
    filter_upwards [hdecomp] with ω he s i
    have hh := he s i
    change Y s ω i = c ω i + localizedFiniteVariation X R A' i s ω + _ at hh
    dsimp only [D]
    rw [hh]
    ring
  have hDc (i : I) : ∀ᵐ ω ∂μ, ContinuousOn (fun s ↦ D i s ω) (Icc 0 H) := by
    filter_upwards [hDref] with ω he
    have hf : (fun s ↦ D i s ω) = fun s ↦ localizedFiniteVariation X R A' i s ω :=
      funext fun s ↦ he s i
    rw [hf]
    exact (localizedFiniteVariation_continuous A'
      (horizonVariation_continuous E a b left right k H) R i ω).continuousOn
  have hDv (i : I) : ∀ᵐ ω ∂μ, BoundedVariationOn (fun s ↦ D i s ω) (Icc 0 H) := by
    filter_upwards [hDref, horizonVariation_bv E a b left right k hH i] with ω he hv
    have hf : (fun s ↦ D i s ω) = fun s ↦ localizedFiniteVariation X R A' i s ω :=
      funext fun s ↦ he s i
    rw [hf]
    exact localizedFiniteVariation_bv A' H R i ω hv
  obtain ⟨C,_,hC⟩ := exists_stateGradient_bound (energy_smooth (I := I)) R
  have hbound : ∀ i s ω, |stateFirst energy (Y s ω) i| ≤ C :=
    fun i s ω ↦ hC _ (stateLocalization_norm_le hc R s ω) i
  have he := finiteRowIto_boundedGradient hB energy_smooth H f c D Y
    (.of_forall fun ω s i ↦ by dsimp only [D]; ring) hcm hD hDc hDv hpred
    (.of_forall (stateLocalization_continuous hc R)) hbound
  refine ⟨C,hbound,?_⟩
  filter_upwards [he,hDref] with ω he hd
  have hf : (fun s i ↦ D i s ω) = fun s i ↦ localizedFiniteVariation X R A' i s ω :=
    funext fun s ↦ funext fun i ↦ hd s i
  rw [hf, energy_stieltjes, energy_covariance] at he
  exact he

end
end MindFormal.A605Feature
