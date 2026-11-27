import MindFormal.Example.TaskPreparations.Boxes
import MindFormal.Example.TaskPreparations.FullNoise
import MindFormal.Example.TaskPreparations.OrdinaryTransfer
import MindFormal.Example.TaskPreparations.DesignDynamics
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! MT18.5's full native comparison covers both bars and either feature deletion. -/
namespace MindFormal.TaskPreparations
noncomputable section
open Set MeasureTheory
open scoped NNReal

theorem design_event {Ω : Type*} [MeasurableSpace Ω] (bar : ℚ) (f g : ℝ)
    (hf : f ∈ Icc (0 : ℝ) (1 / 10)) (hg : g ∈ Icc (0 : ℝ) (1 / 10))
    (G : EquationGround Ω (Coord 10)) (hG : CompletedEquationGround G) :
    let E := designExperiment bar f g hf hg G hG
    ∃ good : Set Ω, MeasurableSet good ∧ 1 - fullFailure 10 ≤ G.μ.real good ∧
      ∀ ω ∈ good, E.own.data.toPhysicalNoiseData.Good ω ∧
        ∀ t ∈ Icc (0 : ℝ) 10,
          ‖mindActivity ((E.supportHistory ω).state t) - designRef f g t‖ < 1 / 10 ^ 55 ∧
          ∀ i, |(E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath t) i -
            designRef f g t i| < 1 / 1000000 := by
  let E := designExperiment bar f g hf hg G hG
  let B := designBox bar f g hf hg G hG
  obtain ⟨good, hm, _, hp, hb⟩ := certified_event B le_rfl rfl rfl rfl
  refine ⟨good, hm, hp, fun ω hω ↦ ⟨(hb ω hω).1, ?_⟩⟩
  have hc := design_reference_continuous f g
  apply ordinary_activity_path (by norm_num) designLinks designStart designTrace bar 20
    (fun i ↦ i == 4 || i == 5 || i == 6) (design_admissible bar)
    E rfl ω (hb ω hω).1 rfl
    (fun t ht ↦ ((hb ω hω).2 t ht).1)
    (fun t ht c ↦ (((hb ω hω).2 t ht).2 c).le)
    (designCoreInput f g) (designRef f g) (designTarget f g)
    (design_input_sum _ _) design_columns design_rows
    hc.1 hc.2 (design_reference_start f g)
    (fun i t ↦ design_deriv f g t i)
    (fun t ht i ↦ design_reference_branch hf hg ht.1 i)
    (fun t ht i ↦ design_reference_target hf hg ht.1 i)
  intro h _ t _
  rw [design_world_eq]
  have hbase := design_baseline hf hg
  exact returned_enclosure _ _ hbase.1 hbase.2.1 10 designCode design_code t (actionPast t h)

end
end MindFormal.TaskPreparations
