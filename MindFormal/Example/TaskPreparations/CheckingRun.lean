import MindFormal.Example.TaskPreparations.Boxes
import MindFormal.Example.TaskPreparations.FullNoise
import MindFormal.Example.TaskPreparations.OrdinaryTransfer
import MindFormal.Example.TaskPreparations.ReferenceDynamics
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Both checking strengths and every quiet/uncertain received case use
one proved native comparison, with the complete prepared matrix and moving bank. -/
namespace MindFormal.TaskPreparations
noncomputable section
open Set MeasureTheory
open scoped NNReal

theorem checking_event {Ω : Type*} [MeasurableSpace Ω] (strength : ℚ)
    (hs : (strength : ℝ) ∈ Icc (0 : ℝ) (3 / 2))
    (G : EquationGround Ω (Coord 8)) (hG : CompletedEquationGround G) (χ : Ω → ℝ)
    (hχ : ∀ ω, χ ω ∈ Icc (0 : ℝ) (1 / 7))
    (hF0 : Measurable[G.filtration 0] χ) :
    let E := checkingExperiment strength G hG χ hχ hF0
    ∃ good : Set Ω, MeasurableSet good ∧ 1 - fullFailure 8 ≤ G.μ.real good ∧
      ∀ ω ∈ good, E.own.data.toPhysicalNoiseData.Good ω ∧
        ∀ t ∈ Icc (0 : ℝ) 10,
          ‖mindActivity ((E.supportHistory ω).state t) - checkingRef strength (χ ω) t‖ <
            1 / 10 ^ 55 ∧
          ∀ i, |(E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath t) i -
            checkingRef strength (χ ω) t i| < 1 / 1000000 := by
  let E := checkingExperiment strength G hG χ hχ hF0
  have hsabs : |(strength : ℝ)| ≤ 3 / 2 := by rw [abs_of_nonneg hs.1]; exact hs.2
  let B := checkingBox strength hsabs G hG χ hχ hF0
  obtain ⟨good, hm, _, hp, hb⟩ := certified_event B le_rfl rfl rfl rfl
  refine ⟨good, hm, hp, fun ω hω ↦ ⟨(hb ω hω).1, ?_⟩⟩
  have hprod : (strength : ℝ) * χ ω ≤ 3 / 14 := by
    nlinarith [(hχ ω).1, (hχ ω).2, hs.1, hs.2]
  have hγ : (strength : ℝ) * χ ω ≤ 22 / 100 := by linarith
  have hbudget : χ ω + (strength : ℝ) * χ ω ≤ 46 / 100 := by linarith [(hχ ω).2]
  have hc := checking_reference_continuous strength (χ ω)
  apply ordinary_activity_path (by norm_num) (checkingLinks strength) checkingStart checkingTrace
    (4 / 25) 20 (fun i ↦ i == 3 || i == 4) (checking_admissible strength)
    E rfl ω (hb ω hω).1 rfl
    (fun t ht ↦ ((hb ω hω).2 t ht).1)
    (fun t ht c ↦ (((hb ω hω).2 t ht).2 c).le)
    (checkingCoreInput (χ ω)) (checkingRef strength (χ ω)) (checkingTarget strength (χ ω))
    (checking_input_sum _) (checking_columns strength) (checking_rows strength hsabs)
    hc.1 hc.2 (checking_reference_start strength (χ ω))
    (fun i t ↦ checking_deriv strength (χ ω) t i)
    (fun t ht i ↦ checking_reference_branch strength hs.1 (hχ ω).1 ht.1 hγ hbudget i)
    (fun t ht i ↦ checking_reference_target strength hs.1 (hχ ω).1 ht.1 hγ hbudget i)
  intro h _ t _
  rw [checking_world_eq]
  have hbase := checking_baseline (hχ ω)
  exact returned_enclosure _ _ hbase.1 hbase.2.1 10 checkingCode checking_code t (actionPast t h)

end
end MindFormal.TaskPreparations
