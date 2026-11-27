import MindFormal.Run.A709HeldConcepts.PreparedRead
set_option linter.style.header false

namespace MindFormal.A709HeldConcepts
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal
variable {Ω A J K Z : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- Actual complete preparation continuations sharing the declared
training past. The physical presentation map does not read actions.
The consumer specifies which views were, and were not, presented during
this training interval. No training success or response event is a field. -/
structure ViewPreparation
    (E : K → CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (view : K → Z) where
  training : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB
  preparing : K → CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB
  trainingH : ℝ≥0
  preparingH : ℝ≥0
  time_order : trainingH ≤ preparingH
  inputMap : ℝ≥0 → Z → GroupInput A N
  trainingView : Icc (0 : ℝ≥0) trainingH → Z
  training_input : ∀ t : Icc (0 : ℝ≥0) trainingH, ∀ ω,
    training.observed.input t ω = inputMap t (trainingView t)
  common_training : ∀ k, ∀ᵐ ω ∂μ, ∀ a t, t ≤ trainingH →
    (preparing k).observed.path a t ω = training.observed.path a t ω ∧
    (preparing k).observed.input t ω = training.observed.input t ω ∧
    (preparing k).observed.rawMode t ω = training.observed.rawMode t ω
  preparation_input : ∀ k t, trainingH < t → t ≤ preparingH → ∀ ω,
    (preparing k).observed.input t ω = inputMap (t - trainingH) (view k)
  prepared_state : ∀ k, ∀ᵐ ω ∂μ, ∀ a,
    (E k).observed.path a 0 ω = (preparing k).observed.path a preparingH ω
  test_input : ∀ k t ω, (E k).observed.input t ω = inputMap t (view k)
  initialInformation : MeasurableSpace Ω
  initialInformation_le : initialInformation ≤ ℱ 0

end
end MindFormal.A709HeldConcepts
