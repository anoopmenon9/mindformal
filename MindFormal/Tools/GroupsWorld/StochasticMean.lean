import MindFormal.Tools.GroupsWorld.FiniteRowRiemann
set_option linter.style.header false

/-! True-martingale expectation for the localized stochastic Itô term.
No expectation-zero statement is asserted for an unstopped local martingale. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open ItoFiltration

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

theorem rowCont_integral_zero (hB : BrownianFiltration μ ℱ B) (T t : ℝ≥0)
    (f : OriginalRow ℱ μ T J) : ∫ ω, rowCont hB T f t ω ∂μ = 0 := by
  have he := rowSlice_setIntegral hB T f (s := 0) (t := t) bot_le MeasurableSet.univ
  simp only [Measure.restrict_univ] at he
  have h0 : (∫ ω, (rowSlice hB T 0 f) ω ∂μ) = 0 := by
    rw [← integral_congr_ae (rowCont_version hB T 0 f)]
    simp only [rowCont_zero, integral_zero]
  rw [integral_congr_ae (rowCont_version hB T t f), ← he, h0]

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem finiteStochasticTerm_integrable (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    {F : (I → ℝ) → ℝ} (hF : ContDiff ℝ 2 F)
    {X : ℝ≥0 → Ω → I → ℝ} (hp : IsStronglyPredictable ℱ X)
    {C : ℝ} (hC : ∀ i s ω, |stateFirst F (X s ω) i| ≤ C)
    (f : I → OriginalRow ℱ μ T J) :
    Integrable (finiteStochasticTerm hB T hF hp hC f) μ := by
  exact integrable_finsetSum _ fun i _ ↦ (rowCont_martingale hB T _).integrable T

theorem finiteStochasticTerm_integral_zero (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    {F : (I → ℝ) → ℝ} (hF : ContDiff ℝ 2 F)
    {X : ℝ≥0 → Ω → I → ℝ} (hp : IsStronglyPredictable ℱ X)
    {C : ℝ} (hC : ∀ i s ω, |stateFirst F (X s ω) i| ≤ C)
    (f : I → OriginalRow ℱ μ T J) :
    ∫ ω, finiteStochasticTerm hB T hF hp hC f ω ∂μ = 0 := by
  simp only [finiteStochasticTerm]
  rw [integral_finsetSum _
    (fun i _ ↦ (rowCont_martingale hB T _).integrable T)]
  simp only [rowCont_integral_zero, Finset.sum_const_zero]

end
end MindFormal.GroupsWorld
