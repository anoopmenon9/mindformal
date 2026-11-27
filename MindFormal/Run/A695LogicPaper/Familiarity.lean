import MindFormal.Run.A695LogicPaper.MixedReports

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper
noncomputable section
open MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E₀ E₁ : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {H₀ H₁ : ℝ≥0} {a₀ a₁ : A}
  (P₀ : MixedReportPreparation E₀ H₀ a₀) (P₁ : MixedReportPreparation E₁ H₁ a₁)

/-- PI11's two distinct completed-response reads under its supplied
preparation distributions. Familiarity gains and losses are evaluated on
the full answer and reason; both arms pay their original-row errors. -/
theorem familiarity_budget :
    μ.real (P₁.ideal ReportKind.agrees)-μ.real (P₀.ideal ReportKind.agrees)-
      (P₀.price+P₁.price) ≤
      μ.real (P₁.classified ReportKind.agrees)-μ.real (P₀.classified ReportKind.agrees) ∧
    μ.real (P₁.classified ReportKind.justified)-μ.real (P₀.classified ReportKind.justified) ≤
      μ.real (P₁.ideal ReportKind.justified)-μ.real (P₀.ideal ReportKind.justified)+
        (P₀.price+P₁.price) := by
  have ha₀ := P₀.probability ReportKind.agrees
  have ha₁ := P₁.probability ReportKind.agrees
  have hj₀ := P₀.probability ReportKind.justified
  have hj₁ := P₁.probability ReportKind.justified
  exact ⟨by linarith,by linarith⟩

theorem familiarity_separation
    (agreement : P₀.price+P₁.price <
      μ.real (P₁.ideal ReportKind.agrees)-μ.real (P₀.ideal ReportKind.agrees))
    (justification : P₀.price+P₁.price <
      μ.real (P₀.ideal ReportKind.justified)-μ.real (P₁.ideal ReportKind.justified)) :
    μ.real (P₀.classified ReportKind.agrees) < μ.real (P₁.classified ReportKind.agrees) ∧
    μ.real (P₁.classified ReportKind.justified) < μ.real (P₀.classified ReportKind.justified) := by
  have hh := familiarity_budget P₀ P₁
  exact ⟨by linarith,by linarith⟩

/-- The source's less-practised ordinary comparison transfers with its
printed complete certificate and reference calibration. It increases
agreement while strictly decreasing premise-based justification. -/
theorem familiar_corner
    (unfamiliar_agreement : μ.real (P₀.ideal ReportKind.agrees)=1/2)
    (familiar_agreement : μ.real (P₁.ideal ReportKind.agrees)=1)
    (unfamiliar_reason : μ.real (P₀.ideal ReportKind.justified)=1/2)
    (familiar_reason : μ.real (P₁.ideal ReportKind.justified)=3/8)
    (paid : P₀.price+P₁.price < 1/8) :
    μ.real (P₀.classified ReportKind.agrees) < μ.real (P₁.classified ReportKind.agrees) ∧
    μ.real (P₁.classified ReportKind.justified) < μ.real (P₀.classified ReportKind.justified) := by
  apply familiarity_separation P₀ P₁
  · rw [unfamiliar_agreement,familiar_agreement]
    linarith
  · rw [unfamiliar_reason,familiar_reason]
    linarith

end
end MindFormal.A695LogicPaper
