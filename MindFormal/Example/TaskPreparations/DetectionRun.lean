import MindFormal.Example.TaskPreparations.Boxes
import MindFormal.Example.TaskPreparations.FullNoise
import MindFormal.Example.TaskPreparations.OrdinaryTransfer
import MindFormal.Example.TaskPreparations.DetectionDynamics
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! The signal/blank preparation's full native comparison event. This is
derived from its original admitted experiment, not a supplied path certificate. -/
namespace MindFormal.TaskPreparations
noncomputable section
open Set MeasureTheory
open scoped NNReal

theorem detection_event {Ω : Type*} [MeasurableSpace Ω] (strength : ℚ)
    (hs : (strength : ℝ) ∈ Icc (0 : ℝ) 1)
    (G : EquationGround Ω (Coord 6)) (hG : CompletedEquationGround G) (μ : Ω → ℝ)
    (hμ : ∀ ω, μ ω ∈ Icc (0 : ℝ) (11 / 100))
    (hF0 : Measurable[G.filtration 0] μ) :
    let E := detectionExperiment strength G hG μ hμ hF0
    ∃ good : Set Ω, MeasurableSet good ∧ 1 - fullFailure 6 ≤ G.μ.real good ∧
      ∀ ω ∈ good, E.own.data.toPhysicalNoiseData.Good ω ∧
        ∀ t ∈ Icc (0 : ℝ) 10,
          ‖mindActivity ((E.supportHistory ω).state t) - detectionRef strength (μ ω) t‖ <
            1 / 10 ^ 55 ∧
          ∀ i, |(E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath t) i -
            detectionRef strength (μ ω) t i| < 1 / 1000000 := by
  let E := detectionExperiment strength G hG μ hμ hF0
  have hsabs : |(strength : ℝ)| ≤ 1 := by rw [abs_of_nonneg hs.1]; exact hs.2
  let B := detectionBox strength hsabs G hG μ hμ hF0
  obtain ⟨good, hm, _, hp, hb⟩ := certified_event B le_rfl rfl rfl rfl
  refine ⟨good, hm, hp, fun ω hω ↦ ⟨(hb ω hω).1, ?_⟩⟩
  have hγ : (strength : ℝ) * μ ω ≤ 11 / 100 := by
    nlinarith [(hμ ω).1, (hμ ω).2, hs.1, hs.2]
  have hc := detection_reference_continuous strength (μ ω)
  apply ordinary_activity_path (by norm_num) (detectionLinks strength) detectionStart detectionTrace
    (9 / 100) 20 (fun i ↦ i == 2 || i == 1) (detection_admissible strength)
    E rfl ω (hb ω hω).1 rfl
    (fun t ht ↦ ((hb ω hω).2 t ht).1)
    (fun t ht c ↦ (((hb ω hω).2 t ht).2 c).le)
    (detectionCoreInput (μ ω)) (detectionRef strength (μ ω)) (detectionTarget strength (μ ω))
    (detection_input_sum _) (detection_columns strength) (detection_rows strength hsabs)
    hc.1 hc.2 (detection_reference_start strength (μ ω))
    (fun i t ↦ detection_deriv strength (μ ω) t i)
    (fun t ht i ↦ detection_reference_branch strength hs.1 (hμ ω) ht.1 hγ i)
    (fun t ht i ↦ detection_reference_target strength hs.1 (hμ ω) ht.1 hγ i)
  intro h _ t _
  rw [detection_world_eq]
  have hbase := detection_baseline (hμ ω)
  exact returned_enclosure _ _ hbase.1 hbase.2.1 10 detectionCode detection_code t (actionPast t h)

end
end MindFormal.TaskPreparations
