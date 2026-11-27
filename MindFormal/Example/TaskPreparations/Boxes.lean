import MindFormal.Example.TaskPreparations.StreamBounds
import MindFormal.Example.TaskPreparations.Noise
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Source-specific OwnBox constructors. Every preparation and every history
is checked against the common coefficient bounds before the probability theorem is used. -/
namespace MindFormal.TaskPreparations
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω]

theorem checking_world_eq (strength : ℚ) (G : EquationGround Ω (Coord 8))
    (hG : CompletedEquationGround G) (χ : Ω → ℝ)
    (hχ : ∀ ω, χ ω ∈ Icc (0 : ℝ) (1 / 7))
    (hF0 : Measurable[G.filtration 0] χ) (ω : Ω) (h : FiniteActionHistory (Fin 8)) (t : ℝ) :
    strictPastInput (checkingExperiment strength G hG χ hχ hF0).world.world t h ω =
      returned 6 (checkingReceived (χ ω)) 10 checkingCode t (actionPast t h) := by
  funext i
  change checkingReceived (χ ω) i + returned 6 0 10 checkingCode t (actionPast t h) i = _
  simp [returned]

theorem design_world_eq (bar : ℚ) (f g : ℝ)
    (hf : f ∈ Icc (0 : ℝ) (1 / 10)) (hg : g ∈ Icc (0 : ℝ) (1 / 10))
    (G : EquationGround Ω (Coord 10)) (hG : CompletedEquationGround G)
    (ω : Ω) (h : FiniteActionHistory (Fin 10)) (t : ℝ) :
    strictPastInput (designExperiment bar f g hf hg G hG).world.world t h ω =
      returned 8 (designReceived f g) 10 designCode t (actionPast t h) := rfl

theorem detection_world_eq (strength : ℚ) (G : EquationGround Ω (Coord 6))
    (hG : CompletedEquationGround G) (μ : Ω → ℝ)
    (hμ : ∀ ω, μ ω ∈ Icc (0 : ℝ) (11 / 100))
    (hF0 : Measurable[G.filtration 0] μ) (ω : Ω) (h : FiniteActionHistory (Fin 6)) (t : ℝ) :
    strictPastInput (detectionExperiment strength G hG μ hμ hF0).world.world t h ω =
      returned 4 (detectionInput (μ ω)) 10 detectionCode t (actionPast t h) := by
  funext i
  change detectionInput (μ ω) i + returned 4 0 10 detectionCode t (actionPast t h) i = _
  simp [returned]

def checkingBox (strength : ℚ) (hs : |(strength : ℝ)| ≤ 3 / 2)
    (G : EquationGround Ω (Coord 8)) (hG : CompletedEquationGround G) (χ : Ω → ℝ)
    (hχ : ∀ ω, χ ω ∈ Icc (0 : ℝ) (1 / 7))
    (hF0 : Measurable[G.filtration 0] χ) :
    OwnBox (checkingExperiment strength G hG χ hχ hF0) 10 := by
  refine ordinaryBox (by norm_num) (checkingLinks strength) checkingStart checkingTrace
    (4 / 25) 20 (fun i ↦ i == 3 || i == 4) (checking_admissible strength)
    (fun i j ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_) _ rfl (fun _ ↦ rfl) ?_
  · fin_cases i <;> fin_cases j <;> norm_num [checkingLinks, abs_mul] <;> linarith
  · fin_cases i <;> norm_num [checkingStart]
  · fin_cases i <;> norm_num [checkingTrace]
  intro ω h _ t _
  rw [checking_world_eq]
  have hb := checking_baseline (hχ ω)
  refine ⟨(returned_enclosure _ _ hb.1 hb.2.1 10 checkingCode checking_code
    t (actionPast t h)).1, ?_⟩
  intro b
  change |(mind (checkingData strength) (checking_admissible strength)).drift.reward _ b| ≤ 2
  unfold checkingData
  rw [table_reward]
  exact returned_delivery _ hb.2.2 10 checkingCode checking_code t (actionPast t h) b

def designBox (bar : ℚ) (f g : ℝ)
    (hf : f ∈ Icc (0 : ℝ) (1 / 10)) (hg : g ∈ Icc (0 : ℝ) (1 / 10))
    (G : EquationGround Ω (Coord 10)) (hG : CompletedEquationGround G) :
    OwnBox (designExperiment bar f g hf hg G hG) 10 := by
  refine ordinaryBox (by norm_num) designLinks designStart designTrace bar 20
    (fun i ↦ i == 4 || i == 5 || i == 6) (design_admissible bar)
    (fun i j ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_) _ rfl (fun _ ↦ rfl) ?_
  · fin_cases i <;> fin_cases j <;> norm_num [designLinks]
  · fin_cases i <;> norm_num [designStart]
  · fin_cases i <;> norm_num [designTrace]
  intro ω h _ t _
  rw [design_world_eq]
  have hb := design_baseline hf hg
  refine ⟨(returned_enclosure _ _ hb.1 hb.2.1 10 designCode design_code t (actionPast t h)).1, ?_⟩
  intro b
  change |(mind (designData bar) (design_admissible bar)).drift.reward _ b| ≤ 2
  unfold designData
  rw [table_reward]
  exact returned_delivery _ hb.2.2 10 designCode design_code t (actionPast t h) b

def detectionBox (strength : ℚ) (hs : |(strength : ℝ)| ≤ 1)
    (G : EquationGround Ω (Coord 6)) (hG : CompletedEquationGround G) (μ : Ω → ℝ)
    (hμ : ∀ ω, μ ω ∈ Icc (0 : ℝ) (11 / 100))
    (hF0 : Measurable[G.filtration 0] μ) :
    OwnBox (detectionExperiment strength G hG μ hμ hF0) 10 := by
  refine ordinaryBox (by norm_num) (detectionLinks strength) detectionStart detectionTrace
    (9 / 100) 20 (fun i ↦ i == 2 || i == 1) (detection_admissible strength)
    (fun i j ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_) _ rfl (fun _ ↦ rfl) ?_
  · fin_cases i <;> fin_cases j <;> norm_num [detectionLinks, abs_mul] <;> linarith
  · fin_cases i <;> norm_num [detectionStart]
  · fin_cases i <;> norm_num [detectionTrace]
  intro ω h _ t _
  rw [detection_world_eq]
  have hb := detection_baseline (hμ ω)
  refine ⟨(returned_enclosure _ _ hb.1 hb.2.1 10 detectionCode detection_code
    t (actionPast t h)).1, ?_⟩
  intro b
  change |(mind (detectionData strength) (detection_admissible strength)).drift.reward _ b| ≤ 2
  unfold detectionData
  rw [table_reward]
  exact returned_delivery _ hb.2.2 10 detectionCode detection_code t (actionPast t h) b

end
end MindFormal.TaskPreparations
