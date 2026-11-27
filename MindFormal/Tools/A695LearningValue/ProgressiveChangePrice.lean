import MindFormal.Tools.A695LearningValue.ProgressiveEnergy
import MindFormal.Tools.A695LearningValue.TiltDistance

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory ProbabilityTheory A617Settling GroupsWorld ItoFiltration Filter
open DeterministicBrownianShift.Joint
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J]
  {ℱ : Filtration ℝ≥0 mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : J → ℝ≥0 → Ω → ℝ}

/-- Bounded progressive paths have genuine Bochner integrable time
sections on every finite real interval. -/
theorem progressive_real_integrable {u : ℝ≥0 → Ω → J → ℝ} (hu : Progressive ℱ u)
    (U : ℝ≥0) (hU : ∀ t ω, ‖u t ω‖ ≤ U) (H : ℝ≥0) (ω : Ω) :
    IntervalIntegrable (fun t : ℝ ↦ u t.toNNReal ω) volume 0 (H : ℝ) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le H.coe_nonneg]
  exact Measure.integrableOn_of_bounded (M := (U : ℝ)) (by simp)
    ((measurable_progressive_path hu ω).comp measurable_real_toNNReal).aestronglyMeasurable
    (Eventually.of_forall fun t ↦ hU t.toNNReal ω)

/-- A bounded progressive change of the original finite Brownian sources
has its joint continuous-path distribution under an equivalent probability
measure. The price for every measurable event is bounded by the actual
deterministic time support; the measure and its price belong to the same
construction. No successful native event is assumed. -/
theorem progressive_change_price (hB : BrownianFiltration μ ℱ B)
    {u : ℝ≥0 → Ω → J → ℝ} (hu : Progressive ℱ u)
    (U : ℝ≥0) (hU : ∀ t ω, ‖u t ω‖ ≤ U) (H : ℝ≥0)
    (D : Set ℝ≥0) (hD : MeasurableSet D) (hzero : ∀ t ∉ D, ∀ ω, u t ω = 0) :
    ∃ Q : Measure Ω, IsProbabilityMeasure Q ∧ (Q ≪ μ ∧ μ ≪ Q) ∧
      ∃ W : Ω → J → C(Icc (0 : ℝ≥0) H, ℝ),
        Measurable W ∧ IdentDistrib W (sourcePaths hB H) Q μ ∧
        (∀ᵐ ω ∂μ, ∀ j t, W ω j t = B j t ω -
          ∫ s in Ioc 0 (t : ℝ≥0), u s ω j ∂timeMeasure) ∧
        ∀ δ : ℝ, 0 < δ → ∀ A : Set Ω, MeasurableSet A →
          |Q.real A-μ.real A| ≤ δ +
            (Real.exp ((Fintype.card J : ℝ)*U^2*
              timeMeasure.real (D ∩ Ioc 0 H))-1)/δ := by
  let f := progressiveLp (μ := μ) hu U hU H
  have hf := progressiveLp_bound (μ := μ) hu U hU H
  refine ⟨boundedTilt hB H f,
    boundedTilt_isProbabilityMeasure hB H f U U.coe_nonneg hf,
    boundedTilt_equivalent hB H f,
    boundedCorrectedPaths hB H f U U.coe_nonneg,
    boundedCorrectedPaths_measurable hB H f U U.coe_nonneg,
    bounded_corrected_paths_law hB H f U U.coe_nonneg hf,?_,?_⟩
  · filter_upwards [boundedCorrectedSource_version hB H f U hf,
      progressiveLp_drift (μ := μ) hu U hU H] with ω hw hd j t
    change boundedCorrectedSource hB H f U j t ω = _
    rw [hw,correctedBrownian,hd j t,min_eq_left t.property.2]
  · intro δ hδ A hA
    exact tilt_event_distance hB H f U.coe_nonneg hf
      (progressive_energy_support (μ := μ) hu U hU H D hD hzero) hδ hA

end
end MindFormal.A695LearningValue
