import MindFormal.Example.TaskPreparations.DetectionReports
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Blank trials retain all outcomes, including no response, in the original law. -/
namespace MindFormal.TaskPreparations
noncomputable section
open Set MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω]
variable (G : EquationGround Ω (Coord 6)) (hG : CompletedEquationGround G) (μ : Ω → ℝ)
  (hμ : ∀ ω, μ ω ∈ Icc (0 : ℝ) (11 / 100)) (hF0 : Measurable[G.filtration 0] μ)

theorem sensitive_blank_with_false_alarms
    (hu : pdf.IsUniform μ (Icc (0 : ℝ) (5 / 1000)) G.μ) :
    let E := detectionExperiment 1 G hG μ hμ hF0
    1 - fullFailure 6 ≤ G.μ.real {ω | (E.supportRecord 4 false 0 ω).2 = Sum.inl 1} ∧
      G.μ.real {ω | (E.supportRecord 4 false 0 ω).2 = Sum.inl 2} ≤ fullFailure 6 := by
  have hp := sensitive_blank G hG μ hμ hF0 hu
  exact ⟨hp, rival_probability (detectionExperiment 1 G hG μ hμ hF0) 4 0 1 2
    (by decide) (fullFailure 6) hp⟩

theorem weak_blank_with_false_alarms
    (hu : pdf.IsUniform μ (Icc (0 : ℝ) (5 / 1000)) G.μ) :
    let E := detectionExperiment (1 / 5) G hG μ hμ hF0
    1 - fullFailure 6 ≤ G.μ.real {ω | (E.supportRecord 4 false 0 ω).2 = Sum.inl 1} ∧
      G.μ.real {ω | (E.supportRecord 4 false 0 ω).2 = Sum.inl 2} ≤ fullFailure 6 := by
  have hp := weak_blank G hG μ hμ hF0 hu
  exact ⟨hp, rival_probability (detectionExperiment (1 / 5) G hG μ hμ hF0) 4 0 1 2
    (by decide) (fullFailure 6) hp⟩

end
end MindFormal.TaskPreparations
