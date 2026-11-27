import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.NativeReads
import MindFormal.Example.RetellingSeparation.Symmetric.QuestionClosure
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.RetellingSeparation.Symmetric
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

theorem detail_pair_cover (i j : Contents) (hi : i = original ∨ i = replacement)
    (hj : j = original ∨ j = replacement) (hne : i ≠ j) (k : Contents)
    (hk : k = original ∨ k = replacement) : k=i ∨ k=j := by
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
    rcases hk with rfl | rfl <;> simp_all

variable {Ω : Type*} [MeasurableSpace Ω]
variable (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
  (hG : CompletedEquationGround G) (use : Use) (sourceQuery high : Bool) (ω : Ω)
local notation "ℰ" => experiment s hs G hG use sourceQuery high preparation
local notation "ℛ" => StateExperiment.supportHistory ℰ ω

/-- Every eligible output is compared at the action release, including the
acknowledgement and all four rating motors. The later cue supplies neither answer. -/
theorem first_question_native_answer
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (i j : Contents) (hi : i = original ∨ i = replacement) (hj : j = original ∨ j = replacement)
    (hne : i ≠ j) (hwin : 1 / 125 < (ℛ).x 100 i)
    (hlead : 3 / 500 < (ℛ).x 100 i - (ℛ).x 100 j) :
    (((ℛ).native horizon false).search 1).event=some (100,i) := by
  have hiout : reportContent i := by
    rcases hi with hi | hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr (Or.inl hi))
  apply event_at_release _ (first_action_release s hs G hG use sourceQuery high ω horizon
    (by norm_num [horizon])) (by norm_num [horizon]) i
  · rw [action_guard,ite_eq_left hiout]
    linarith
  · intro k hki hkq
    rw [action_score,action_score]
    have hkout := qualified_report_content s hs G hG use sourceQuery high ω 100 k hkq
    by_cases hkdetail : k=original ∨ k=replacement
    · rcases detail_pair_cover i j hi hj hne k hkdetail with hki' | hkj
      · exact (hki hki').elim
      · subst k
        linarith
    · have hkbg := reportContent_background k hkout (not_or.mp hkdetail).1 (not_or.mp hkdetail).2
      have hkcue := reportContent_ne_cue k hkout sourceQuery
      have hx := (question_closed_activity_bounds s hs G hG use sourceQuery high ω hω hb 100
        ⟨(by norm_num [delay,questionLength,epsilon]),le_rfl⟩).2 k hkbg hkcue
      have hn : 16*innovationAllowance < (1/125 : ℝ) := by norm_num [innovationAllowance,epsilon]
      linarith

theorem first_question_native_focus
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (he : 23 / 50 - 4 * innovationAllowance ≤ (ℛ).x 100 event)
    (ho : ∀ i, i ≠ event → (ℛ).x 100 i ≤ 8 / 25 + 8 * innovationAllowance) :
    (((ℛ).native horizon true).search 100).event=some (100,event) := by
  have h99 := delay_native_releases s hs G hG use sourceQuery high ω hω hb 99 (by
    rw [focus_pause]
    norm_num only [Nat.cast_ofNat,mul_one]
    exact delay_gt.le)
  have h99' := native_schedule_local_transfer (a:=delay) ((ℛ).native delay true) ((ℛ).native
    horizon true)
    (by norm_num [delay,questionLength,epsilon,horizon])
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) 99 _ event h99 (by
      rw [focus_pause]
      norm_num only [Nat.cast_ofNat,mul_one]
      exact delay_gt.le)
  have hrel := ((ℛ).native horizon true).next_release 99 _ event h99'
  norm_num [focus_pause] at hrel
  have hm := focused_event_margin s hs G hG use sourceQuery high ω hω hb 100
    ⟨by norm_num,by norm_num [horizon]⟩ he ho
  exact event_at_release _ hrel (by norm_num [horizon]) event
    (by linarith [hm.1]) (fun i hi _ ↦ by linarith [hm.2 i hi])

end
end MindFormal.RetellingSeparation.Symmetric
