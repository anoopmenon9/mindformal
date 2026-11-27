import MindFormal.Tools.SourceReplay
import Mathlib.Probability.Process.HittingTime
set_option linter.style.header false

namespace MindFormal.BrownianFiltration
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
attribute [local instance] Classical.propDecidable

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Countable J]
  {μ : Measure Ω} {F : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}

/-- One source event, before all times and coordinates. -/
def sourceGood (B : J → ℝ≥0 → Ω → ℝ) (ω : Ω) : Prop :=
  ∀ j, Continuous (fun t ↦ B j t ω) ∧ B j 0 ω = 0

theorem sourceGood_ae (hB : BrownianFiltration μ F B) :
    ∀ᵐ ω ∂μ, sourceGood B ω :=
  ae_all_iff.mpr fun j ↦ (hB.brownian j).cont.and (hB.brownian j).eval_zero_ae_eq_zero

theorem sourceGood_measurable (hB : BrownianFiltration μ F B)
    (complete : ∀ s : Set Ω, μ s = 0 → MeasurableSet[F 0] s) :
    MeasurableSet[F 0] {ω | sourceGood B ω} := by
  simpa only [Set.compl_ofPred, not_not] using
    (complete {ω | ¬ sourceGood B ω} (ae_iff.mp hB.sourceGood_ae)).compl

/-- Continuous, zero-origin versions on the original completed filtration.
Only a single initial null event is changed. -/
def continuousSources (B : J → ℝ≥0 → Ω → ℝ) (ω : Ω) (j : J) : C(ℝ≥0, ℝ) :=
  if h : sourceGood B ω then ⟨fun t ↦ B j t ω, (h j).1⟩ else 0

omit mΩ [Countable J] in
theorem continuousSources_zero (ω : Ω) (j : J) : continuousSources B ω j 0 = 0 := by
  unfold continuousSources
  split_ifs with h
  · exact (h j).2
  · rfl

theorem continuousSources_eq (hB : BrownianFiltration μ F B) :
    ∀ᵐ ω ∂μ, ∀ j t, continuousSources B ω j t = B j t ω := by
  filter_upwards [hB.sourceGood_ae] with ω h j t
  simp [continuousSources, h]

theorem continuousSources_adapted (hB : BrownianFiltration μ F B)
    (complete : ∀ s : Set Ω, μ s = 0 → MeasurableSet[F 0] s) (j : J) :
    Adapted F (fun t ω ↦ continuousSources B ω j t) := by
  classical
  intro t
  have hg := F.mono (show (0 : ℝ≥0) ≤ t from bot_le) _
    (hB.sourceGood_measurable complete)
  have hm := (hB.adapted j t).measurable
  let : MeasurableSpace Ω := F t
  convert Measurable.ite hg hm (measurable_const (a := (0 : ℝ))) using 1
  · funext ω
    dsimp only [continuousSources]
    split_ifs <;> rfl
  · exact Classical.decPred _

theorem continuousSources_measurable (hB : BrownianFiltration μ F B)
    (complete : ∀ s : Set Ω, μ s = 0 → MeasurableSet[F 0] s) :
    Measurable (continuousSources B) := by
  exact Measurable.of_eval fun j ↦ ContinuousMap.measurable_iff_eval.mpr fun t ↦
    (hB.continuousSources_adapted complete j t).mono (F.le t) le_rfl

/-- The complete source past, as continuous paths, is stopped-measurable.
This is derived on the original filtration, not a supplied retained-state hold. -/
theorem stoppedSources_measurable (hB : BrownianFiltration μ F B)
    (complete : ∀ s : Set Ω, μ s = 0 → MeasurableSet[F 0] s)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime F (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    Measurable[hτ.measurableSpace]
      (fun ω j ↦ SourceReplay.stopped (τ ω) (continuousSources B ω j)) := by
  have hm j s : Measurable[hτ.measurableSpace]
      (fun ω ↦ continuousSources B ω j (min s (τ ω))) := by
    have hp : IsStronglyProgressive F
        (fun t ω ↦ continuousSources B ω j (min s t)) := by
      apply StronglyAdapted.isStronglyProgressive_of_continuous
      · intro t
        exact ((hB.continuousSources_adapted complete j (min s t)).mono
          (F.mono (min_le_right _ _)) le_rfl).stronglyMeasurable
      · intro ω
        exact (continuousSources B ω j).continuous.comp (continuous_const.min continuous_id)
    exact measurable_stoppedValue hp hτ
  let X := fun ω j ↦ SourceReplay.stopped (τ ω) (continuousSources B ω j)
  change Measurable[hτ.measurableSpace] X
  let : MeasurableSpace Ω := hτ.measurableSpace
  exact Measurable.of_eval fun j ↦ ContinuousMap.measurable_iff_eval.mpr (hm j)

end
end MindFormal.BrownianFiltration
