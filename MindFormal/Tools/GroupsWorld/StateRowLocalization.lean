import MindFormal.Tools.GroupsWorld.StateLocalization
import MindFormal.Tools.GroupsWorld.BandProcess
import MindFormal.Tools.GroupsWorld.RowStopping
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! The localized state still has its original row integral. Initial
events and state stops are applied to the loading, not to a replacement
Brownian motion or a supplied identification field. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open ItoFiltration

variable {Ω I J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] [Fintype I] [Countable J]
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}

def stateLocalizedRow (T : ℝ≥0) (X : ℝ≥0 → Ω → I → ℝ)
    (ha : StronglyAdapted ℱ X) (hc : ∀ ω, Continuous fun s ↦ X s ω) (R : ℝ≥0)
    (f : OriginalRow ℱ μ T J) : OriginalRow ℱ μ T J :=
  initialRow T (stateInitialBall X R) (measurableSet_stateInitialBall ha R)
    (restrictRow T (stopSet (exitTime X R))
      (measurableSet_stopSet (isStoppingTime_exitTime ha hc R)) f)

theorem rowCont_stateLocalizedRow (hB : BrownianFiltration μ ℱ B)
    (T : ℝ≥0) (X : ℝ≥0 → Ω → I → ℝ)
    (ha : StronglyAdapted ℱ X) (hc : ∀ ω, Continuous fun s ↦ X s ω) (R : ℝ≥0)
    (f : OriginalRow ℱ μ T J) :
    ∀ᵐ ω ∂μ, ∀ s, rowCont hB T (stateLocalizedRow T X ha hc R f) s ω =
      (stateInitialBall X R).indicator (stoppedProcess (rowCont hB T f) (exitTime X R) s) ω := by
  filter_upwards [rowCont_initialRow hB T (stateInitialBall X R)
    (measurableSet_stateInitialBall ha R)
    (restrictRow T (stopSet (exitTime X R))
      (measurableSet_stopSet (isStoppingTime_exitTime ha hc R)) f),
    rowCont_stopSet hB T f (isStoppingTime_exitTime ha hc R)] with ω hi hs s
  rw [show rowCont hB T (stateLocalizedRow T X ha hc R f) s ω =
    (stateInitialBall X R).indicator
      (rowCont hB T (restrictRow T (stopSet (exitTime X R))
        (measurableSet_stopSet (isStoppingTime_exitTime ha hc R)) f) s) ω from hi s]
  by_cases hω : ω ∈ stateInitialBall X R
  · rw [indicator_of_mem hω, indicator_of_mem hω, hs s]
  · rw [indicator_of_notMem hω, indicator_of_notMem hω]

def localizedInitial (X : ℝ≥0 → Ω → I → ℝ) (R : ℝ≥0) (c : Ω → I → ℝ) : Ω → I → ℝ :=
  (stateInitialBall X R).indicator c

def localizedFiniteVariation (X : ℝ≥0 → Ω → I → ℝ) (R : ℝ≥0)
    (A : I → ℝ≥0 → Ω → ℝ) (i : I) : ℝ≥0 → Ω → ℝ :=
  fun s ↦ (stateInitialBall X R).indicator (stoppedProcess (A i) (exitTime X R) s)

theorem stateLocalization_decomposition (hB : BrownianFiltration μ ℱ B)
    (T : ℝ≥0) (f : I → OriginalRow ℱ μ T J) (c : Ω → I → ℝ)
    (A : I → ℝ≥0 → Ω → ℝ) (X : ℝ≥0 → Ω → I → ℝ)
    (ha : StronglyAdapted ℱ X) (hc : ∀ ω, Continuous fun s ↦ X s ω)
    (hX : ∀ᵐ ω ∂μ, ∀ s i, X s ω i = c ω i + A i s ω + rowCont hB T (f i) s ω)
    (R : ℝ≥0) :
    ∀ᵐ ω ∂μ, ∀ s i, stateLocalization X R s ω i =
      localizedInitial X R c ω i + localizedFiniteVariation X R A i s ω +
        rowCont hB T (stateLocalizedRow T X ha hc R (f i)) s ω := by
  filter_upwards [hX, ae_all_iff.mpr fun i ↦ rowCont_stateLocalizedRow hB T X ha hc R (f i)]
    with ω hXω hfω s i
  rw [hfω i s]
  by_cases hω : ω ∈ stateInitialBall X R
  · simpa only [stateLocalization, localizedInitial, localizedFiniteVariation,
      indicator_of_mem hω, stoppedProcess] using
      hXω (min (s : WithTop ℝ≥0) (exitTime X R ω)).untopA i
  · simp only [stateLocalization, localizedInitial, localizedFiniteVariation,
      indicator_of_notMem hω, Pi.zero_apply, add_zero]

end
end MindFormal.GroupsWorld
