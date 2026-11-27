import MindFormal.Example.TaskPreparations.LearnerActivity
import MindFormal.Example.TaskPreparations.StreamBounds
import MindFormal.Example.TaskPreparations.SourceFields
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! The learner's actual received stream, including every native return,
and the complete III drift on its original physical run. -/
namespace MindFormal.TaskPreparations
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

theorem learner_input (speed : ℚ) (hs : 0 < speed)
    (G : EquationGround Ω (Coord 5)) (hG : CompletedEquationGround G) (ω : Ω)
    (hω : (learnerExperiment speed hs G hG).own.data.toPhysicalNoiseData.Good ω)
    {t : ℝ} (ht : 0 ≤ t) :
    let F := (learnerExperiment speed hs G hG).supportHistory ω
    (∀ i, F.input t i ∈ Icc (0 : ℝ) 100) ∧
    (∀ i, |F.input t i - learnerCoreInput i| ≤ 2 * tiny) ∧
    (∀ b, |F.data.reward (F.input t) b - learnerKappa b| ≤ 2 * tiny) := by
  let E := learnerExperiment speed hs G hG
  apply actual_input_property E hω ht
    (fun u ↦ (∀ i, u i ∈ Icc (0 : ℝ) 100) ∧
      (∀ i, |u i - learnerCoreInput i| ≤ 2 * tiny) ∧
      (∀ b, |E.mind.drift.reward u b - learnerKappa b| ≤ 2 * tiny))
  intro h _
  change (∀ i, returned 3 learnerReceived (1 / 2) learnerCode t (actionPast t h) i ∈
    Icc (0 : ℝ) 100) ∧ _
  have he := returned_enclosure learnerReceived learnerCoreInput learner_baseline.1
    learner_baseline.2.1 (1 / 2) learnerCode learner_code t (actionPast t h)
  refine ⟨he.1, he.2, fun b ↦ ?_⟩
  change |(mind (learnerData speed) (learner_admissible speed hs)).drift.reward
    (returned 3 learnerReceived (1 / 2) learnerCode t (actionPast t h)) b - learnerKappa b| ≤ _
  unfold learnerData
  rw [table_reward]
  have hb := bonus_bounds 3 learnerCode learner_code
    (pulseMark (1 / 2) t (actionPast t h)) (if b = 0 then plus 3 else minus 3)
  have hbase : learnerReceived (if b = 0 then plus 3 else minus 3) =
      learnerKappa b * tiny := by
    fin_cases b <;> norm_num [learnerReceived, learnerKappa, plus, minus] ; ring
  unfold returned
  rw [hbase]
  have hid (z : ℝ) : (learnerKappa b * tiny + z) / tiny - learnerKappa b = z / tiny := by
    field_simp [tiny_pos.ne']
    ring
  rw [hid, abs_of_nonneg (div_nonneg hb.1 tiny_pos.le)]
  apply (div_le_iff₀ tiny_pos).mpr
  nlinarith [hb.2]

theorem learner_native_III (speed : ℚ) (hs : 0 < speed)
    (G : EquationGround Ω (Coord 5)) (hG : CompletedEquationGround G) (ω : Ω)
    (t : ℝ) (i : Fin 5) (b : Fin 2) :
    let F := (learnerExperiment speed hs G hG).supportHistory ω
    assembledDrift F.data (F.input t) (F.pulse t) (F.state t)
      (.inr (.inr (.inl (i, b, ())))) =
      mindTrace (F.state t) i () * learnerEta speed b *
        (F.data.reward (F.input t) b + ∑ j,
          (tiny * (mindActivity (F.state t) j - mindTrace (F.state t) j ()) -
            mindTrace (F.state t) j ()) * mindValue (F.state t) j b ()) := by
  dsimp only
  let F := (learnerExperiment speed hs G hG).supportHistory ω
  change (mind (learnerData speed) (learner_admissible speed hs)).drift.presence _ *
    (mind (learnerData speed) (learner_admissible speed hs)).drift.η b *
    (mind (learnerData speed) (learner_admissible speed hs)).drift.response _ b = _
  rw [show (mind (learnerData speed) (learner_admissible speed hs)).drift.η b =
      learnerEta speed b by
    fin_cases b <;> norm_num [learnerEta, mind, learnerData, RationalMind.toInstance,
      EquationInstance.drift, data]]
  have hp : (mind (learnerData speed) (learner_admissible speed hs)).drift.presence
      (mindTrace (F.state t) i) = mindTrace (F.state t) i () := by
    unfold learnerData
    rw [table_presence]
  have hr (z : Fin 2 → ℝ) :
      (mind (learnerData speed) (learner_admissible speed hs)).drift.response z b = z b := by
    unfold learnerData
    rw [table_response]
  rw [hp, hr]
  congr 1
  exact learner_residual_formula speed hs (F.state t) (F.input t)
    (fun j ↦ (F.realPath t).property.2 j ()) b

theorem learner_loading (speed : ℚ) (hs : 0 < speed)
    (G : EquationGround Ω (Coord 5)) (hG : CompletedEquationGround G)
    (z : InstanceArguments 5 2 Unit Unit) (c : Coord 5) :
    ∑ j, ((learnerExperiment speed hs G hG).mind.amplitude z c j) ^ 2 ≤
      (innovationLoading c) ^ 2 := by
  rcases c with c | (c | (c | c)) <;>
    simp [learnerExperiment, experiment, mind, learnerData, RationalMind.toInstance,
      data, innovationLoading, apply_ite Rat.cast]

end
end MindFormal.TaskPreparations
