import MindFormal.Example.TaskPreparations.DetectionRun
import MindFormal.Example.TaskPreparations.DetectionMargins
import MindFormal.Example.TaskPreparations.NativeActs
import MindFormal.Example.TaskPreparations.UniformEvents
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! The four MT18.6 native reports with the printed uniform received laws.
The observed answer is slot zero of V by physical time four, including all competitors. -/
namespace MindFormal.TaskPreparations
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]
variable (G : EquationGround Ω (Coord 6)) (hG : CompletedEquationGround G) (μ : Ω → ℝ)
  (hμ : ∀ ω, μ ω ∈ Icc (0 : ℝ) (11 / 100)) (hF0 : Measurable[G.filtration 0] μ)

theorem detection_report_on_event (strength : ℚ) (ω : Ω) (w : Fin 6)
    (hw : w = 2 ∨ w = 1)
    (hscore : ∀ t ∈ Icc (0 : ℝ) 10, ∀ i,
      |((detectionExperiment strength G hG μ hμ hF0).supportHistory ω).reads.scores false
          (((detectionExperiment strength G hG μ hμ hF0).supportHistory ω).realPath t) i -
        detectionRef strength (μ ω) t i| < 1 / 1000000)
    (hmargins : 9 / 100 + 1 / 1000000 < detectionRef strength (μ ω) 4 w ∧
      ∀ t ∈ Icc (0 : ℝ) 4, ∀ j, j ≠ w → (j = 2 ∨ j = 1) →
        detectionRef strength (μ ω) t j < 9 / 100 - 1 / 1000000) :
    ((detectionExperiment strength G hG μ hμ hF0).supportRecord 4 false 0 ω).2 = Sum.inl w := by
  let E := detectionExperiment strength G hG μ hμ hF0
  have hbar : E.mind.reads.actionBar = (9 / 100 : ℝ) := by
    norm_num [E, detectionExperiment, experiment, mind, RationalMind.toInstance,
      detectionData, data]
  have hout : E.mind.reads.outputs w = true := by
    rcases hw with rfl | rfl <;> rfl
  obtain ⟨t, _, ht⟩ := first_act_from_margins E ω 4 w (detectionRef strength (μ ω)) hout
    (fun t ht i ↦ hscore t ⟨ht.1, ht.2.trans (by norm_num)⟩ i)
    (by rw [hbar]; exact hmargins.1)
    (by
      intro t ht j hj ho
      rw [hbar]
      apply hmargins.2 t ht j hj
      change (j == 2 || j == 1) = true at ho
      simpa [or_comm] using ho)
  exact congrArg Prod.snd ht

theorem sensitive_signal (hu : pdf.IsUniform μ (Icc (9 / 100 : ℝ) (11 / 100)) G.μ) :
    1 - fullFailure 6 ≤ G.μ.real {ω |
      ((detectionExperiment 1 G hG μ hμ hF0).supportRecord 4 false 0 ω).2 = Sum.inl 2} := by
  let := G.probability
  obtain ⟨good, _, hp, hc⟩ := detection_event 1 (by norm_num) G hG μ hμ hF0
  apply mass_from_good_ae G.μ hp (uniform_interval_ae hu)
  intro ω hω hsignal
  have hm := detection_present_margins hsignal
  apply detection_report_on_event G hG μ hμ hF0 1 ω 2 (Or.inl rfl)
    (fun t ht ↦ ((hc ω hω).2 t ht).2)
  simp only [Rat.cast_one]
  refine ⟨hm.1, fun t ht j hj ho ↦ ?_⟩
  rcases ho with rfl | rfl
  · exact False.elim (hj rfl)
  · exact hm.2 t ht

theorem absent_uniform (strength : ℚ) (hs : (strength : ℝ) ∈ Icc (0 : ℝ) 1)
    (a b : ℝ) (hu : pdf.IsUniform μ (Icc a b) G.μ)
    (hgamma : ∀ z ∈ Icc a b, 0 ≤ (strength : ℝ) * z ∧ (strength : ℝ) * z ≤ 22 / 1000) :
    1 - fullFailure 6 ≤ G.μ.real {ω |
      ((detectionExperiment strength G hG μ hμ hF0).supportRecord 4 false 0 ω).2 = Sum.inl 1} := by
  let := G.probability
  obtain ⟨good, _, hp, hc⟩ := detection_event strength hs G hG μ hμ hF0
  apply mass_from_good_ae G.μ hp (uniform_interval_ae hu)
  intro ω hω hcase
  have hm := detection_absent_margins (hgamma (μ ω) hcase).1 (hgamma (μ ω) hcase).2
  apply detection_report_on_event G hG μ hμ hF0 strength ω 1 (Or.inr rfl)
    (fun t ht ↦ ((hc ω hω).2 t ht).2)
  refine ⟨hm.1, fun t ht j hj ho ↦ ?_⟩
  rcases ho with rfl | rfl
  · exact hm.2 t ht
  · exact False.elim (hj rfl)

theorem sensitive_blank (hu : pdf.IsUniform μ (Icc (0 : ℝ) (5 / 1000)) G.μ) :
    1 - fullFailure 6 ≤ G.μ.real {ω |
      ((detectionExperiment 1 G hG μ hμ hF0).supportRecord 4 false 0 ω).2 = Sum.inl 1} := by
  apply absent_uniform G hG μ hμ hF0 1 (by norm_num) 0 (5 / 1000) hu
  intro z hz
  norm_num
  constructor <;> linarith [hz.1, hz.2]

theorem weak_signal (hu : pdf.IsUniform μ (Icc (9 / 100 : ℝ) (11 / 100)) G.μ) :
    1 - fullFailure 6 ≤ G.μ.real {ω |
      ((detectionExperiment (1 / 5) G hG μ hμ hF0).supportRecord 4 false 0 ω).2 = Sum.inl 1} := by
  apply absent_uniform G hG μ hμ hF0 (1 / 5) (by norm_num) (9 / 100) (11 / 100) hu
  intro z hz
  norm_num
  constructor <;> linarith [hz.1, hz.2]

theorem weak_blank (hu : pdf.IsUniform μ (Icc (0 : ℝ) (5 / 1000)) G.μ) :
    1 - fullFailure 6 ≤ G.μ.real {ω |
      ((detectionExperiment (1 / 5) G hG μ hμ hF0).supportRecord 4 false 0 ω).2 = Sum.inl 1} := by
  apply absent_uniform G hG μ hμ hF0 (1 / 5) (by norm_num) 0 (5 / 1000) hu
  intro z hz
  norm_num
  constructor <;> linarith [hz.1, hz.2]

end
end MindFormal.TaskPreparations
