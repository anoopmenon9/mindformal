import MindFormal.Run.A630GameLearning.Centered
import MindFormal.Run.A678NativeEncounter.Occupation

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A630GameLearning.Sequential
noncomputable section
open MeasureTheory ProbabilityTheory GroupsWorld A678NativeEncounter
open scoped NNReal ENNReal

variable {Ω A J S : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace S] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- The source's EXISTING full stationary calendar occupation, realized
as the entering law of the native stationary averaging experiment. This
identifies a measure, not a writer mean or a desired centered equation.
Retained information includes actual input, clocks, pulses and predictive
history; a writer read below must match its complete native expression. -/
structure CalendarRealization (τ : Ω → ℝ≥0) (retained : Ω × ℝ → S) : Prop where
  duration_measurable : Measurable τ
  retained_measurable : Measurable retained
  positive : DurationOccupation.mean μ τ ≠ 0
  finite : DurationOccupation.mean μ τ ≠ ∞
  law : μ.map (fun ω ↦ occupationState E retained (ω, 0)) = nativeOccupation E τ retained

theorem calendar_read (τ : Ω → ℝ≥0) (retained : Ω × ℝ → S)
    (H : CalendarRealization E τ retained)
    (f : (((a : A) → MindState (Fin (N a)) (n a) (V a) (Λ a)) × S) → ℝ)
    (hf : Measurable f) :
    (∫ z, f z ∂nativeOccupation E τ retained) =
      ∫ ω, f (occupationState E retained (ω, 0)) ∂μ := by
  rw [← H.law]
  exact integral_map (by
    exact ((measurable_occupationState E H.retained_measurable).comp
      (measurable_id.prodMk measurable_const)).aemeasurable) hf.aestronglyMeasurable

end
end MindFormal.A630GameLearning.Sequential
