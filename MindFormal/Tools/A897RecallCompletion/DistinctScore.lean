import MindFormal.Tools.A897RecallCompletion.ConditionalList
import Mathlib.MeasureTheory.Integral.Bochner.Set

set_option linter.style.header false
set_option linter.style.longLine false

/-! A finite score counts membership, so repeated reports cannot add a
second correct word. Its expectation is the sum of literal event masses. -/
namespace MindFormal.A897RecallCompletion
noncomputable section
open Set MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

def distinctScore (events : Fin 12 → Set Ω) (ω : Ω) : ℝ := by
  classical
  exact ((Finset.univ.filter (fun j ↦ ω ∈ events j)).card : ℝ)

omit [MeasurableSpace Ω] in
theorem distinctScore_sum (events : Fin 12 → Set Ω) (ω : Ω) :
    distinctScore events ω = ∑ j, (events j).indicator (fun _ ↦ (1 : ℝ)) ω := by
  classical
  simp only [distinctScore, Set.indicator_apply]
  exact (Finset.sum_boole (fun j ↦ ω ∈ events j) Finset.univ).symm

theorem expected_distinctScore (events : Fin 12 → Set Ω)
    (hmeas : ∀ j, MeasurableSet (events j)) :
    (∫ ω, distinctScore events ω ∂μ) = ∑ j, μ.real (events j) := by
  simp only [distinctScore_sum]
  rw [integral_finsetSum _ (fun j _ ↦ (integrable_const (1 : ℝ)).indicator (hmeas j))]
  exact Finset.sum_congr rfl (fun j _ ↦ integral_indicator_one (hmeas j))

omit [IsProbabilityMeasure μ] in
/-- In the balanced design each category has mass 1/12 at each serial
position. Thus the expected distinct category score equals the mean of
the twelve conditional recall probabilities. -/
theorem balanced_distinct_mean (events fibres : Fin 12 → Set Ω)
    (hbal : ∀ j, μ.real (fibres j) = 1 / 12) :
    (∑ j, μ.real (events j ∩ fibres j)) =
      twelveMean (fun j ↦ μ.real (events j ∩ fibres j) / μ.real (fibres j)) := by
  unfold twelveMean
  simp only [hbal, div_eq_mul_inv]
  rw [← Finset.sum_mul]
  ring

end
end MindFormal.A897RecallCompletion
