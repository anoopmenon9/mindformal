import MindFormal.Tools.GroupsWorld.RowVariation
import MindFormal.Tools.GroupsWorld.EnergyRestriction
import StochasticCalculus.ItoFormulaPartition
set_option linter.style.header false

/-! The actual partition limits commute with original-ground stopping,
including the completed-cell convention used by weighted bracket sums. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
open ItoFiltration StochasticCalculus

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] [Countable J] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

theorem rowCont_stoppedVariation (hB : BrownianFiltration μ ℱ B)
    (T : ℝ≥0) (f : OriginalRow ℱ μ T J) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ℱ τ) (t : ℝ≥0) :
    HasQuadraticVariationInProbabilityAt (stoppedProcess (rowCont hB T f) τ) μ t
      (stoppedProcess (rowEnergyPath f) τ t) := by
  apply (rowCont_quadraticVariation hB T
    (restrictRow T (stopSet τ) (measurableSet_stopSet hτ) f) t).congr
  · intro s
    exact (rowCont_stopSet hB T f hτ).mono fun _ h ↦ h s
  · exact (rowEnergyPath_stopSet f hτ).mono fun _ h ↦ h t

theorem rowCont_stoppedCrossVariation (hB : BrownianFiltration μ ℱ B)
    (T : ℝ≥0) (f g : OriginalRow ℱ μ T J) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ℱ τ) (t : ℝ≥0) :
    TendstoInMeasure μ (fun n ↦ quadraticCovariationApprox
      (stoppedProcess (rowCont hB T f) τ) (stoppedProcess (rowCont hB T g) τ) t (n + 1))
      atTop (stoppedProcess (rowCovPath f g) τ t) := by
  apply (rowCont_crossVariation hB T
    (restrictRow T (stopSet τ) (measurableSet_stopSet hτ) f)
    (restrictRow T (stopSet τ) (measurableSet_stopSet hτ) g) t).congr
  · intro n
    filter_upwards [rowCont_stopSet hB T f hτ, rowCont_stopSet hB T g hτ]
      with ω hf hg
    simp only [quadraticCovariationApprox, hf, hg]
  · exact (rowCovPath_stopSet f g hτ).mono fun _ h ↦ h t

theorem rowCont_variationBefore (hB : BrownianFiltration μ ℱ B)
    (T : ℝ≥0) (f : OriginalRow ℱ μ T J) (t a : ℝ≥0) (ha : a ∈ Set.Icc 0 t) :
    TendstoInMeasure μ (fun n ↦ quadraticVariationBeforeStopApprox
      (rowCont hB T f) t (n + 1) a) atTop (rowEnergyPath f (min t a)) := by
  have hmod : IsContinuousProcessModification (rowCont hB T f) (rowCont hB T f) μ :=
    ⟨fun _ ↦ Filter.EventuallyEq.rfl, rowCont_continuous hB T f⟩
  exact hmod.quadraticVariationBeforeStopApprox_tendstoInMeasure
    (fun s ↦ (rowCont_memLp hB T s f).aestronglyMeasurable) t a ha _
    (rowCont_stoppedVariation hB T f (isStoppingTime_const ℱ a) t)

end
end MindFormal.GroupsWorld
