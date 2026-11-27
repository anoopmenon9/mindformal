import MindFormal.Tools.GroupsWorld.FiniteCalculus
import MindFormal.Tools.GroupsWorld.FiniteLimits
import MindFormal.Tools.GroupsWorld.RowRiemann
set_option linter.style.header false

/-! The stochastic first-order term for a finite state, retaining each
full countable original loading row. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open ItoFiltration

variable {Ω I J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [Fintype I] [DecidableEq I] {ℱ : Filtration ℝ≥0 mΩ}

def stateGradientProcess (F : (I → ℝ) → ℝ) (X : ℝ≥0 → Ω → I → ℝ) (i : I) : ℝ≥0 → Ω → ℝ :=
  fun s ω ↦ stateFirst F (X s ω) i

theorem stateGradient_predictable {F : (I → ℝ) → ℝ} (hF : ContDiff ℝ 2 F)
    {X : ℝ≥0 → Ω → I → ℝ} (hp : IsStronglyPredictable ℱ X) (i : I) :
    IsStronglyPredictable ℱ (stateGradientProcess F X i) :=
  (stateFirst_continuous hF i).comp_stronglyMeasurable hp

variable [IsProbabilityMeasure μ] {B : J → ℝ≥0 → Ω → ℝ}

def finiteStochasticTerm (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    {F : (I → ℝ) → ℝ} (hF : ContDiff ℝ 2 F)
    {X : ℝ≥0 → Ω → I → ℝ} (hp : IsStronglyPredictable ℱ X)
    {C : ℝ} (hC : ∀ i s ω, |stateFirst F (X s ω) i| ≤ C)
    (f : I → OriginalRow ℱ μ T J) (ω : Ω) : ℝ :=
  ∑ i, rowCont hB T (rowWeight T (stateGradientProcess F X i)
    (stateGradient_predictable hF hp i) (hC i) (f i)) T ω

theorem finiteRowRiemann_tendsto (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    {F : (I → ℝ) → ℝ} (hF : ContDiff ℝ 2 F)
    {X : ℝ≥0 → Ω → I → ℝ} (hp : IsStronglyPredictable ℱ X)
    (hc : ∀ᵐ ω ∂μ, Continuous fun s ↦ X s ω)
    {C : ℝ} (hC : ∀ i s ω, |stateFirst F (X s ω) i| ≤ C)
    (f : I → OriginalRow ℱ μ T J) :
    TendstoInMeasure μ
      (fun n ω ↦ ∑ i, rowRiemannSum (rowCont hB T (f i)) (stateGradientProcess F X i) T n ω)
      atTop (finiteStochasticTerm hB T hF hp hC f) := by
  apply tendstoInMeasure_finsetSum_real Finset.univ
  intro i _
  apply rowRiemannSum_tendsto hB T _ (stateGradient_predictable hF hp i) (hC i)
  filter_upwards [hc] with ω hω
  exact ((stateFirst_continuous hF i).comp hω).continuousOn

end
end MindFormal.GroupsWorld
