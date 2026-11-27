import MindFormal.Run.A695LogicPaper.CompleteWeighted

set_option linter.style.header false

namespace MindFormal.A695LogicPaper
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
    {N n : A → ℕ} {V Λ : A → Type*}
    [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
    {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

omit [Fintype J] in
/-- An external interpretation decorates the complete experiment. Its
physical projection includes the world, pending returns, original drivers
and both native records, so the same solution rule keeps all of them. -/
theorem annotation_physical_identity {Labels : Type*} (a b : Labels) :
    ((E,a) : _ × Labels).1=((E,b) : _ × Labels).1 := rfl

omit E in
/-- Opposite answers on one physically identical experiment incur
complementary errors. The measurability hypothesis is only the ordinary
read-event requirement, and supplies neither answer nor accuracy. -/
theorem annotation_opposite_errors (S : Set Ω) (hS : MeasurableSet S) :
    μ.real S+μ.real Sᶜ=1 ∧ ¬(μ.real S < 1/2 ∧ μ.real Sᶜ < 1/2) := by
  have hc := measureReal_compl hS (μ := μ)
  simp only [measureReal_def,measure_univ,ENNReal.toReal_one] at hc
  change μ.real Sᶜ=1-μ.real S at hc
  constructor
  · linarith
  · rintro ⟨h₁,h₂⟩
    linarith

end
end MindFormal.A695LogicPaper
