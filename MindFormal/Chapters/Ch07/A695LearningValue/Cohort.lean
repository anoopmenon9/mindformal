import MindFormal.Run.A595Carried.ActCohort
import MindFormal.Example.A695LearningValue.Cohort
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair A595Carried
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}


/-- RC10.22 on the actual first native act, with one-sided threshold errors,
all rival and carried release margins, and original row failure price. The
constructed active example and the release-only counterexample are included. -/
@[clause "12.30" 21]
theorem result_12_30_21_L698
    (E : ℝ → CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (a : A) (H : ℝ≥0) (i : Fin (N a)) (C : ∀ θ, CorridorControl (E θ) a H)
    (R : ∀ θ ω, (C θ).ReadBounds ω false) (d : ℝ → Ω → ℝ)
    {lo hi c e ε : ℝ} (hlohi : lo < hi) (he : 0 ≤ e)
    (bar : ∀ θ, ((E θ).observed.member a).reads.actionBar = θ)
    (output : ∀ θ, ((E θ).observed.member a).reads.outputs i = true)
    (price : ∀ θ, (C θ).failure ≤ ε)
    (release : ∀ θ ω, ω ∈ (C θ).enclosure →
      d θ ω ≤ ((E θ).observed.release a ω false : ℝ) ∧
        ((E θ).observed.release a ω false : ℝ) ≤ H)
    (error : ∀ θ ω, ω ∈ (C θ).enclosure → (R θ ω).scoreL i * (C θ).error ≤ e)
    (endpoint : ∀ θ ω, ω ∈ (C θ).enclosure → (C θ).referenceScore ω false H i = c)
    (mono : ∀ θ ω, ω ∈ (C θ).enclosure →
      MonotoneOn (fun t ↦ (C θ).referenceScore ω false t i) (Icc (d θ ω) (H : ℝ)))
    (rivals : ∀ θ ω, ω ∈ (C θ).enclosure → ∀ t ∈ Icc (d θ ω) (H : ℝ), ∀ j, j ≠ i →
      ((E θ).observed.member a).reads.outputs j = true →
        ((R θ ω).scoreL i + (R θ ω).scoreL j) * (C θ).error <
          (C θ).referenceScore ω false t i - (C θ).referenceScore ω false t j)
    (hp : IntervalIntegrable (fun θ ↦ μ.real (completeFirstAct (E θ) a H i)) volume lo hi) :
    (|(∫ θ in lo..hi, μ.real (completeFirstAct (E θ) a H i))/(hi - lo)-
      max 0 (min 1 ((c - lo)/(hi - lo)))| ≤ e/(hi - lo) + ε) ∧
      (∀ {Ω₀ : Type*} [MeasurableSpace Ω₀]
        (B₀ : EquationGround Ω₀ A595Carried.Active.Coord) (hB₀ : CompletedEquationGround B₀),
        EvaluatedCohort B₀ hB₀) ∧ ReleaseMismatch := by
  exact ⟨complete_cohort_certificate E a H i C R d hlohi he bar output price
    release error endpoint mono rivals hp, fun B₀ hB₀ ↦ evaluated_cohort B₀ hB₀,
    release_mismatch⟩

end
end MindFormal.A695LearningValue
