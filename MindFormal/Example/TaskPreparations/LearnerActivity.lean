import MindFormal.Example.TaskPreparations.LearnerCoefficients
import MindFormal.Example.TaskPreparations.FullNoise
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Activity and trace caps for the fast learner precede any value cap.
The target's global upper bound and D4 suffice, with the original raw innovations. -/
namespace MindFormal.TaskPreparations
noncomputable section
open Set MeasureTheory
open scoped NNReal

theorem learner_activity_trace {Ω : Type*} [MeasurableSpace Ω]
    (speed : ℚ) (hs : 0 < speed) (G : EquationGround Ω (Coord 5))
    (hG : CompletedEquationGround G) (ω : Ω)
    (hnoise : ∀ t ∈ Icc (0 : ℝ) 2, ∀ c,
      |((learnerExperiment speed hs G hG).supportHistory ω).driver t.toNNReal c| ≤ tiny) :
    let F := (learnerExperiment speed hs G hG).supportHistory ω
    ∀ t ∈ Icc (0 : ℝ) 2,
      (∀ i, mindActivity (F.state t) i ∈ Icc (0 : ℝ) 2) ∧
      (∀ i, mindTrace (F.state t) i () ∈ Icc (0 : ℝ) 2) ∧
      (∀ i, |mindTrace (F.state t) i () - learnerR0 i| ≤ 4 * tiny) := by
  let E := learnerExperiment speed hs G hG
  let F := E.supportHistory ω
  have hstart : F.state 0 = (E.start.state ω).val := physicalGlobal_state_zero F
  have hx0 (i : Fin 5) : mindActivity (F.state 0) i ≤ 1 := by
    rw [hstart]
    change ((learnerStart i : ℚ) : ℝ) ≤ 1
    fin_cases i <;> norm_num [learnerStart]
  have hr0 (i : Fin 5) : mindTrace (F.state 0) i () = learnerR0 i := by
    rw [hstart]
    change ((learnerTrace i : ℚ) : ℝ) = learnerR0 i
    fin_cases i <;> norm_num [learnerTrace, learnerR0]
  have hr02 (i : Fin 5) : mindTrace (F.state 0) i () ≤ 2 := by
    rw [hr0]
    unfold learnerR0
    split_ifs <;> norm_num
  have hg : F.data.activity.g = (1 / 100 : ℝ) := by
    change ((1 / 100 : ℚ) : ℝ) = _
    norm_num
  have hx (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 2) (i : Fin 5) :
      mindActivity (F.state t) i ∈ Icc (0 : ℝ) 2 := by
    refine ⟨(F.realPath t).property.1 i, ?_⟩
    have hh := (abs_le.mp (F.activity_near_targetConv i (fun s hs ↦ hnoise s hs _) t ht)).2
    have hm := F.targetConv_le i ht.1
    rw [hg] at hm
    have hmax : max (mindActivity (F.state 0) i) (1 - 1 / 100) ≤ (1 : ℝ) :=
      max_le (hx0 i) (by norm_num)
    have hsmall : 2 * tiny < 1 := by norm_num [tiny]
    linarith
  have hr (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 2) (i : Fin 5) :
      mindTrace (F.state t) i () ∈ Icc (0 : ℝ) 2 := by
    refine ⟨(F.realPath t).property.2 i (), ?_⟩
    apply F.trace_le ht.1 (le_rfl : (2 : ℝ) ≤ 2)
      (fun j l ↦ by cases l; exact hr02 j)
    intro s hs j
    exact (hx s ⟨hs.1, hs.2.trans ht.2⟩ j).2
  have hrate : F.data.rate () = tiny := tinyQ_cast
  change ∀ t ∈ Icc (0 : ℝ) 2,
    (∀ i, mindActivity (F.state t) i ∈ Icc (0 : ℝ) 2) ∧
    (∀ i, mindTrace (F.state t) i () ∈ Icc (0 : ℝ) 2) ∧
    (∀ i, |mindTrace (F.state t) i () - learnerR0 i| ≤ 4 * tiny)
  intro t ht
  refine ⟨hx t ht, hr t ht, fun i ↦ ?_⟩
  have hb := F.coord_bound (.inr (.inr (.inr (i, ())))) rfl ht.1
    (K := 2 * tiny) (fun s hs ↦ by
      change |F.data.rate () * (mindActivity (F.state s) i - mindTrace (F.state s) i ())| ≤ _
      rw [hrate, abs_mul, abs_of_pos tiny_pos]
      have ha := hx s ⟨hs.1.le, hs.2.le.trans ht.2⟩ i
      have hb := hr s ⟨hs.1.le, hs.2.le.trans ht.2⟩ i
      have hab : |mindActivity (F.state s) i - mindTrace (F.state s) i ()| ≤ 2 :=
        abs_le.mpr ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩
      nlinarith [mul_le_mul_of_nonneg_left hab tiny_pos.le])
  change |mindTrace (F.state t) i () - mindTrace (F.state 0) i ()| ≤
    2 * tiny * t + |mindTrace (F.driver t.toNNReal) i ()| at hb
  rw [F.driver_trace, abs_zero, add_zero] at hb
  rw [hr0] at hb
  have hh := mul_le_mul_of_nonneg_left ht.2 (show 0 ≤ 2 * tiny from by linarith [tiny_pos])
  linarith

end
end MindFormal.TaskPreparations
