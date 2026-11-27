import MindFormal.Run.A605Feature.Floor
import MindFormal.Tools.A605Feature.Square
import MindFormal.Tools.GroupsWorld.RowHorizon
set_option linter.style.header false
set_option linter.unusedFintypeInType false

/-! Exact energy dynamics of the two moving native activity paths.
Every finite native horizon is reached by an original equation window and
an actual state exit. Localizations are removed on the whole native prefix,
including the finite-variation path, not merely at the final endpoint. -/
namespace MindFormal.A605Feature
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld GivenCompleteHistory
open scoped NNReal BigOperators Topology
open ItoFiltration

variable {Ω A J I : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype I]
  [DecidableEq I] [Fintype J] {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : History (A := A) (N := N) (n := n) (V := V) (Λ := Λ) (hB := hB))
  (a b : A) (left : I → Fin (N a)) (right : I → Fin (N b))

def horizonDifference (k : ℕ) (H : ℝ≥0) (s : ℝ≥0) (ω : Ω) : I → ℝ :=
  windowDifference E a b left right k (min s H) ω

def horizonVariation (k : ℕ) (H : ℝ≥0) (i : I) (s : ℝ≥0) (ω : Ω) : ℝ :=
  windowVariation E a b left right k i (min s H) ω

def horizonRows (k : ℕ) {H : ℝ≥0} (hH : H ≤ k) (i : I) : OriginalRow ℱ μ H J :=
  horizonRow hH (differenceRow E a b left right k i)

omit [DecidableEq I] [Fintype I] [Fintype J] in
theorem horizonDifference_adapted [Finite I] (k : ℕ) (H : ℝ≥0) :
    StronglyAdapted ℱ (horizonDifference E a b left right k H) :=
  fun s ↦ (windowDifference_adapted E a b left right k (min s H)).mono
    (ℱ.mono (min_le_left s H))

omit [DecidableEq I] [Fintype J] [Fintype I] in
theorem horizonDifference_continuous (k : ℕ) (H : ℝ≥0) (ω : Ω) :
    Continuous (fun s ↦ horizonDifference E a b left right k H s ω) :=
  (windowDifference_continuous E a b left right k ω).comp
    (continuous_id.min continuous_const)

omit [DecidableEq I] [Fintype I] [Fintype J] in
theorem horizon_decomposition (k : ℕ) {H : ℝ≥0} (hH : H ≤ k) [Finite I] :
    ∀ᵐ ω ∂μ, ∀ s i, horizonDifference E a b left right k H s ω i =
      difference E a b left right 0 ω i + horizonVariation E a b left right k H i s ω +
        rowCont hB H (horizonRows E a b left right k hH i) s ω := by
  filter_upwards [window_decomposition E a b left right k,
    ae_all_iff.mpr fun i ↦ rowCont_horizon hB hH
      (differenceRow E a b left right k i)] with ω he hr s i
  exact (he (min s H) i).trans (by rw [horizonRows, hr i s]; rfl)

omit [DecidableEq I] [Fintype I] [Fintype J] in
theorem horizonVariation_adapted
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) (k : ℕ) (H : ℝ≥0) (i : I) :
    StronglyAdapted ℱ (horizonVariation E a b left right k H i) :=
  fun s ↦ (windowVariation_adapted E a b left right hnull k i (min s H)).mono
    (ℱ.mono (min_le_left s H))

omit [DecidableEq I] [Fintype I] [Fintype J] in
theorem horizonVariation_continuous (k : ℕ) (H : ℝ≥0) (i : I) (ω : Ω) :
    Continuous (fun s ↦ horizonVariation E a b left right k H i s ω) :=
  (windowVariation_continuous E a b left right k i ω).comp
    (continuous_id.min continuous_const)

omit [DecidableEq I] [Fintype I] [Fintype J] in
theorem horizonVariation_bv (k : ℕ) {H : ℝ≥0} (hH : H ≤ k) (i : I) :
    ∀ᵐ ω ∂μ, BoundedVariationOn (fun s ↦ horizonVariation E a b left right k H i s ω)
      (Icc 0 H) := by
  filter_upwards [windowVariation_bv E a b left right k i] with ω hv
  have hvH := hv.mono (Icc_subset_Icc_right hH)
  have hs := boundedVariationOn_stopped (windowVariation E a b left right k i)
    (fun _ ↦ (H : WithTop ℝ≥0)) H ω hvH
  simpa only [horizonVariation, stoppedProcess, ← WithTop.coe_min,
    WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe] using hs

/-- Localized Itô with the actual difference innovation, complete drift
and singular normal push. No energy bound or desired identity is a premise. -/
theorem local_distance
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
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
  obtain ⟨C,hC,he⟩ := localizedRowIto hB energy_smooth H
    (horizonRows E a b left right k hH) (difference E a b left right 0)
    (horizonVariation E a b left right k H) (horizonDifference E a b left right k H)
    (horizonDifference_adapted E a b left right k H)
    (horizonDifference_continuous E a b left right k H)
    (horizon_decomposition E a b left right k hH)
    (by
      have hm := (horizonDifference_adapted E a b left right k H 0).measurable.mono
        (ℱ.le 0) le_rfl
      convert hm using 1
      funext ω i
      simp only [horizonDifference, windowDifference, zero_min])
    (horizonVariation_adapted E a b left right hnull k H)
    (horizonVariation_continuous E a b left right k H)
    (horizonVariation_bv E a b left right k hH) R
  refine ⟨C,hC,he.mono ?_⟩
  intro ω hω
  rw [energy_stieltjes, energy_covariance] at hω
  exact hω


open MathFin.ItoIntegralL2 (timeMeasure)

def nativeWriterDifference (t : ℝ≥0) (ω : Ω) (i : I) : ℝ :=
  writer E a ω t (.inr (.inl (left i))) - writer E b ω t (.inr (.inl (right i)))

def nativeVariation (H : ℝ≥0) (i : I) (t : ℝ≥0) (ω : Ω) : ℝ :=
  timePrimitive H (fun s ↦ nativeWriterDifference E a b left right s ω i) t +
    normalDifference E a b left right t ω i

omit [DecidableEq I] [Fintype I] [Fintype J] in
theorem horizonVariation_native [Finite I] (k : ℕ) {H : ℝ≥0} (hH : H ≤ k) :
    ∀ᵐ ω ∂μ, H ≤ (E.equations.window k).time ω → ∀ i,
      EqOn (fun s ↦ horizonVariation E a b left right k H i s ω)
        (fun s ↦ nativeVariation E a b left right H i s ω) (Icc 0 H) := by
  have hpatch (i : I) := continuousPatch_ae (windowDrift_continuous E a b left right k i)
  have he (i : I) : ∀ᵐ ω ∂μ, H ≤ (E.equations.window k).time ω →
      EqOn (fun s ↦ horizonVariation E a b left right k H i s ω)
        (fun s ↦ nativeVariation E a b left right H i s ω) (Icc 0 H) := by
    filter_upwards [hpatch i, (E.equations.window k).drift_native] with ω hp hn hwin s hs
    change windowVariation E a b left right k i (min s H) ω = _
    rw [min_eq_left hs.2, windowVariation, hp s]
    change (∫ u in Ioc 0 (min s (k : ℝ≥0)),
      (E.equations.window k).drift a (u,ω) (.inr (.inl (left i))) -
      (E.equations.window k).drift b (u,ω) (.inr (.inl (right i))) ∂timeMeasure) +
      (E.observed.push a (min s ((E.equations.window k).time ω)) ω (.inr (.inl (left i))) -
      E.observed.push b (min s ((E.equations.window k).time ω)) ω (.inr (.inl (right i)))) = _
    rw [min_eq_left (hs.2.trans hH), min_eq_left (hs.2.trans hwin)]
    dsimp only [nativeVariation, timePrimitive]
    rw [min_eq_left hs.2]
    apply congrArg (fun z : ℝ ↦ z + normalDifference E a b left right s ω i)
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (Ioc_subset_Ioc_right (hs.2.trans hH)) hn,
      ae_restrict_mem measurableSet_Ioc] with u hu hut
    simp only [hu a, hu b, ite_eq_left (hut.2.trans (hs.2.trans hwin))]
    rfl
  filter_upwards [ae_all_iff.mpr he] with ω hω hwin i
  exact hω i hwin

end
end MindFormal.A605Feature
