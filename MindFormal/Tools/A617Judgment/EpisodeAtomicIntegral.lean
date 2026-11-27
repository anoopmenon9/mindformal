import MindFormal.Tools.A617Judgment.EpisodeCounts
import MindFormal.Tools.A617Judgment.EpisodeEulerMeasure
set_option linter.style.header false

/-! Integrals against the constructed clock are actual sums over its
retained atom coordinates and chronological schedule. -/
namespace MindFormal.A617Judgment.Episodes.Clock
noncomputable section
open MeasureTheory Set Finset
open LevyStochCalc.Poisson
open scoped BigOperators
variable {M : Type*} [MeasurableSpace M] [MeasurableSingletonClass M]

theorem finitePart_integrable (ω : Space M) (K : ℕ) (f : ℝ × M → ℝ) :
    Integrable f (finitePart ω K) := by
  unfold finitePart pieceMeasure
  apply integrable_finsetSum_measure.mpr
  intro n _
  apply integrable_finsetSum_measure.mpr
  intro j _
  exact integrable_dirac (by simp)

theorem integral_finitePart (ω : Space M) (K : ℕ) (f : ℝ × M → ℝ) :
    ∫ z, f z ∂finitePart ω K =
      ∑ n ∈ range K, ∑ j ∈ range (ω n).1.down, f (point ω n j) := by
  unfold finitePart pieceMeasure
  rw [integral_finsetSum_measure]
  · apply Finset.sum_congr rfl
    intro n _
    rw [integral_finsetSum_measure (fun j _ ↦ integrable_dirac (by simp))]
    simp only [integral_dirac,point]
  · intro n _
    exact integrable_finsetSum_measure.mpr (fun j _ ↦ integrable_dirac (by simp))

variable {I : Type*} [MeasurableSpace I] [MeasurableSingletonClass I]

omit [MeasurableSingletonClass I] in
open Classical in
theorem integral_clock_schedule (ω : Space (I → I)) (hω : Good ω)
    {t : ℝ} {K : ℕ} (htK : t < K) (f : ℝ × (I → I) → ℝ)
    [MeasurableSingletonClass (I → I)] :
    (∫ z, f z ∂(superposition ω).restrict (Euler.past t)) =
      ((schedule ω K).map (fun e ↦ if e.1 ≤ t then f e else 0)).sum := by
  unfold Euler.past
  rw [restrict_eq_finitePart ω hω htK]
  rw [← integral_indicator (measurableSet_Iic.prod MeasurableSet.univ),integral_finitePart,
    sum_schedule]
  apply Finset.sum_congr rfl
  intro n _
  apply Finset.sum_congr rfl
  intro j _
  simp only [Set.indicator,Set.mem_prod,Set.mem_Iic,Set.mem_univ,and_true]

end
end MindFormal.A617Judgment.Episodes.Clock
