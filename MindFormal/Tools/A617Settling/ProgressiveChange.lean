import MindFormal.Tools.A617Settling.CorrectedPaths
import MindFormal.Tools.GroupsWorld.ProgressiveParameters
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Bounded progressive drift may be removed on a finite horizon. The
predictable representative has the same time integral on every path;
equivalence and the joint continuous Brownian path law are proved. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology ItoFiltration GroupsWorld
open DeterministicBrownianShift.Joint
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal ENNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J]
  {ℱ : Filtration ℝ≥0 mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : J → ℝ≥0 → Ω → ℝ}

theorem progressiveCoordinate_memLp {u : ℝ≥0 → Ω → J → ℝ} (hu : Progressive ℱ u)
    (U : ℝ≥0) (hU : ∀ t ω, ‖u t ω‖ ≤ U) (T : ℝ≥0) (j : J) :
    MemLp (fun p ↦ boundedPredVersion U u p j) 2 (predMeasure ℱ μ T) := by
  have hm := (continuous_apply j).comp_stronglyMeasurable
    (stronglyMeasurable_boundedPredVersion hu U hU (measurable_progressive_path hu))
  exact MemLp.of_bound hm.aestronglyMeasurable U (Eventually.of_forall fun p ↦
    (norm_le_pi_norm (boundedPredVersion U u p) j).trans (norm_boundedPredVersion_le U u p))

def progressiveLp {u : ℝ≥0 → Ω → J → ℝ} (hu : Progressive ℱ u)
    (U : ℝ≥0) (hU : ∀ t ω, ‖u t ω‖ ≤ U) (T : ℝ≥0) (j : J) :
    Lp ℝ 2 (predMeasure ℱ μ T) :=
  (progressiveCoordinate_memLp (μ := μ) hu U hU T j).toLp _

theorem progressiveLp_bound {u : ℝ≥0 → Ω → J → ℝ} (hu : Progressive ℱ u)
    (U : ℝ≥0) (hU : ∀ t ω, ‖u t ω‖ ≤ U) (T : ℝ≥0) (j : J) :
    ∀ᵐ p ∂predMeasure ℱ μ T, |progressiveLp (μ := μ) hu U hU T j p| ≤ U := by
  filter_upwards [(progressiveCoordinate_memLp (μ := μ) hu U hU T j).coeFn_toLp] with p hp
  rw [progressiveLp, hp]
  exact (norm_le_pi_norm (boundedPredVersion U u p) j).trans
    (norm_boundedPredVersion_le U u p)

theorem progressiveLp_drift {u : ℝ≥0 → Ω → J → ℝ} (hu : Progressive ℱ u)
    (U : ℝ≥0) (hU : ∀ t ω, ‖u t ω‖ ≤ U) (T : ℝ≥0) :
    ∀ᵐ ω ∂μ, ∀ j t, driftPath (fun p ↦ progressiveLp (μ := μ) hu U hU T j p) T t ω =
      ∫ s in Ioc 0 (min t T), u s ω j ∂timeMeasure := by
  have hm j := (continuous_apply j).comp_stronglyMeasurable
    (stronglyMeasurable_boundedPredVersion hu U hU (measurable_progressive_path hu))
  have he j := driftPath_congr_pred T (Lp.stronglyMeasurable
    (progressiveLp (μ := μ) hu U hU T j)).measurable (hm j).measurable
    (progressiveCoordinate_memLp (μ := μ) hu U hU T j).coeFn_toLp
  filter_upwards [ae_all_iff.mpr he] with ω hω j t
  rw [hω j t]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae
    (ae_boundedPredVersion_eq hU (measurable_progressive_path hu) ω)] with s hs
  exact congrFun hs j

theorem progressive_change_paths (hB : BrownianFiltration μ ℱ B)
    {u : ℝ≥0 → Ω → J → ℝ} (hu : Progressive ℱ u)
    (U : ℝ≥0) (hU : ∀ t ω, ‖u t ω‖ ≤ U) (T : ℝ≥0) :
    ∃ Q : Measure Ω, IsProbabilityMeasure Q ∧ (Q ≪ μ ∧ μ ≪ Q) ∧
      ∃ W : Ω → J → C(Icc (0 : ℝ≥0) T, ℝ),
        IdentDistrib W (sourcePaths hB T) Q μ ∧
        ∀ᵐ ω ∂μ, ∀ j t, W ω j t = B j t ω -
          ∫ s in Ioc 0 (t : ℝ≥0), u s ω j ∂timeMeasure := by
  let f := progressiveLp (μ := μ) hu U hU T
  have hf := progressiveLp_bound (μ := μ) hu U hU T
  refine ⟨boundedTilt hB T f,
    boundedTilt_isProbabilityMeasure hB T f U U.coe_nonneg hf,
    boundedTilt_equivalent hB T f,
    boundedCorrectedPaths hB T f U U.coe_nonneg,
    bounded_corrected_paths_law hB T f U U.coe_nonneg hf, ?_⟩
  filter_upwards [boundedCorrectedSource_version hB T f U hf,
    progressiveLp_drift (μ := μ) hu U hU T] with ω hw hd j t
  change boundedCorrectedSource hB T f U j t ω = _
  rw [hw, correctedBrownian, hd j t, min_eq_left t.property.2]

end
end MindFormal.A617Settling
