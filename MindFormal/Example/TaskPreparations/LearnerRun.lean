import MindFormal.Example.TaskPreparations.LearnerValue
import MindFormal.Example.TaskPreparations.LearnerRelations
import MindFormal.Example.TaskPreparations.PoolTube
import MindFormal.Example.TaskPreparations.ActivityTransfer
import MindFormal.Example.TaskPreparations.Acquisition
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! A derived common event for the complete fast/slow experiment: the
full pool, native focus and returns continue while II and both III kinds move. -/
namespace MindFormal.TaskPreparations
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

def learnerScore (speed t : ℝ) (i : Fin 5) : ℝ :=
  learnerRef t i + learnerValueRef speed t i 0 - learnerValueRef speed t i 1

theorem learner_reference_target (t : ℝ) (i : Fin 5) :
    referenceTarget learnerCoreInput (fun _ _ ↦ 0) (learnerRef t) i = learnerTarget i := by
  fin_cases i <;> norm_num [referenceTarget, learnerCoreInput, learnerTarget]

theorem learner_activity_path {Ω : Type*} [MeasurableSpace Ω]
    (speed : ℚ) (hspeed : 0 < speed)
    (G : EquationGround Ω (Coord 5)) (hG : CompletedEquationGround G) (ω : Ω)
    (hω : (learnerExperiment speed hspeed G hG).own.data.toPhysicalNoiseData.Good ω)
    (hnoise : ∀ t ∈ Icc (0 : ℝ) 2, ∀ c,
      |((learnerExperiment speed hspeed G hG).supportHistory ω).driver t.toNNReal c| ≤ tiny) :
    ∀ t ∈ Icc (0 : ℝ) 2,
      ‖mindActivity (((learnerExperiment speed hspeed G hG).supportHistory ω).state t) -
        learnerRef t‖ < 1 / 10 ^ 55 := by
  let E := learnerExperiment speed hspeed G hG
  let F := E.supportHistory ω
  have hX : Continuous learnerRef := continuous_pi fun i ↦
    continuous_iff_continuousAt.mpr fun t ↦ (learner_reference_deriv t i).continuousAt
  have hstart : mindActivity (F.state 0) = learnerRef 0 := by
    rw [physicalGlobal_state_zero F]
    funext i
    exact (learner_reference_start i).symm
  have hν : F.data.activity.ν = 1 := by change ((1 : ℚ) : ℝ) = _; norm_num
  apply activity_transfer_until F learnerRef (fun _ ↦ learnerTarget) hX continuous_const
    (fun i t ↦ learner_reference_deriv t i) hstart hν (H := 2) (by norm_num)
    (fun t ht i ↦ hnoise t ht _) (fun t ht htube i ↦ ?_)
  have hb := learner_activity_trace speed hspeed G hG ω hnoise t ht
  have hW := learner_relation_path speed hspeed G hG ω hω hnoise t ht
  have hi := learner_input speed hspeed G hG ω hω ht.1
  have he := target_in_tube (by norm_num) learnerCoreInput (F.input t) (F.pulse t)
    (mindActivity (F.state t)) (learnerRef t) (fun j ↦ mindTrace (F.state t) j ())
    (mindValue (F.state t)) (mindRelation (F.state t)) (fun _ _ ↦ 0) hi.1 (F.pulse_mem t)
    (fun j ↦ by rw [abs_of_nonneg (hb.1 j).1]; exact (hb.1 j).2)
    (fun j ↦ by rw [abs_of_nonneg (hb.2.1 j).1]; exact (hb.2.1 j).2)
    hi.2.1 (fun j k ↦ by simpa using (hW j k).le) learner_input_sum
    (by intro j; simp) (by intro j; norm_num) htube
    (by intro j; fin_cases j <;> norm_num [learnerCoreInput]) i
  rw [learner_reference_target] at he
  change |normalizedTarget E.mind.drift.activity.σ E.mind.drift.activity.g
    (assembledInputs E.mind.drift (F.input t) (F.pulse t) (F.state t)) i - learnerTarget i| ≤ _
  change |normalizedTarget
    (mind (learnerData speed) (learner_admissible speed hspeed)).drift.activity.σ
    (mind (learnerData speed) (learner_admissible speed hspeed)).drift.activity.g
    (assembledInputs (mind (learnerData speed) (learner_admissible speed hspeed)).drift
      (F.input t) (F.pulse t) (F.state t)) i - learnerTarget i| ≤ _
  unfold learnerData
  rw [table_target]
  exact he

theorem learner_event {Ω : Type*} [MeasurableSpace Ω]
    (speed : ℚ) (hspeed : 0 < speed) (hs1 : speed ≤ 1)
    (G : EquationGround Ω (Coord 5)) (hG : CompletedEquationGround G) :
    let E := learnerExperiment speed hspeed G hG
    ∃ good : Set Ω, MeasurableSet good ∧ 1 - fullFailure 5 ≤ G.μ.real good ∧
      ∀ ω ∈ good, E.own.data.toPhysicalNoiseData.Good ω ∧
        ∀ t ∈ Icc (0 : ℝ) 2,
          (∀ i b, |mindValue ((E.supportHistory ω).state t) i b () -
            learnerValueRef speed t i b| < 10000 * tiny) ∧
          (∀ i, |(E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath t) i -
            learnerScore speed t i| < 1 / 1000000) := by
  let E := learnerExperiment speed hspeed G hG
  obtain ⟨good, hm, hp, hg⟩ := constant_event E (H := 2) le_rfl (by norm_num)
    (by norm_num) (learner_loading speed hspeed G hG)
  refine ⟨good, hm, hp, fun ω hω ↦ ⟨(hg ω hω).1, ?_⟩⟩
  let F := E.supportHistory ω
  have hn (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 2) (c) : |F.driver t.toNNReal c| ≤ tiny :=
    ((hg ω hω).2 t.toNNReal (by simpa using Real.toNNReal_le_toNNReal ht.2) c).le
  have ha := learner_activity_path speed hspeed G hG ω (hg ω hω).1 hn
  have hv := learner_value_path speed hspeed hs1 G hG ω (hg ω hω).1 hn
  intro t ht
  refine ⟨hv t ht, fun i ↦ ?_⟩
  have hx : |mindActivity (F.state t) i - learnerRef t i| < 1 / 10 ^ 55 :=
    (norm_le_pi_norm (mindActivity (F.state t) - learnerRef t) i).trans_lt (ha t ht)
  have heq : F.reads.scores false (F.realPath t) i =
      mindActivity (F.state t) i + mindValue (F.state t) i 0 () - mindValue (F.state t) i 1 () := by
    change (mind (learnerData speed) (learner_admissible speed hspeed)).reads.scores false _ i = _
    unfold learnerData
    rw [table_output]
    rfl
  rw [heq]
  have hid : mindActivity (F.state t) i + mindValue (F.state t) i 0 () -
      mindValue (F.state t) i 1 () - learnerScore speed t i =
      (mindActivity (F.state t) i - learnerRef t i) +
        (mindValue (F.state t) i 0 () - learnerValueRef speed t i 0) -
        (mindValue (F.state t) i 1 () - learnerValueRef speed t i 1) := by
    unfold learnerScore
    ring
  rw [hid]
  have hh := (abs_sub
    ((mindActivity (F.state t) i - learnerRef t i) +
      (mindValue (F.state t) i 0 () - learnerValueRef speed t i 0))
    (mindValue (F.state t) i 1 () - learnerValueRef speed t i 1)).trans
    (add_le_add (abs_add_le _ _) le_rfl)
  have hsize : 1 / (10 : ℝ) ^ 55 + 2 * (10000 * tiny) < 1 / 1000000 := by norm_num [tiny]
  linarith [hv t ht i 0, hv t ht i 1]

end
end MindFormal.TaskPreparations
