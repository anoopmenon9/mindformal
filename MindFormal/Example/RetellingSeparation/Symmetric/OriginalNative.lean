import MindFormal.Example.RetellingSeparation.Symmetric.NativeScores
import MindFormal.Example.RetellingSeparation.Symmetric.CueEndpoint
import MindFormal.Example.RetellingSeparation.Symmetric.QuestionNative
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.RetellingSeparation.Symmetric
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω]
variable (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
  (hG : CompletedEquationGround G) (ω : Ω)
local notation "ℰ" => experiment s hs G hG Use.original false false preparation
local notation "ℛ" => StateExperiment.supportHistory ℰ ω

theorem original_release_lead
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance) :
    1/25 < (ℛ).x 100 original ∧
      3/100 < (ℛ).x 100 original-(ℛ).x 100 replacement :=
  cue_used_release_activities s hs G hG Use.original false ω hω hb original replacement
    (Or.inl ⟨rfl,rfl⟩) (Or.inr rfl) (by simp [ordinaryInput,original,replacement])

theorem original_native_answer
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance) :
    (((ℛ).native horizon false).search 1).event=some (100,original) := by
  have hh := original_release_lead s hs G hG ω hω hb
  exact first_question_native_answer s hs G hG Use.original false false ω hω hb
    original replacement (Or.inl rfl) (Or.inr rfl) (by norm_num [original,replacement])
    (by linarith [hh.1]) (by linarith [hh.2])

theorem original_question_strict
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (j : Contents) (hj : j ≠ original)
    (hq : 0 ≤ (ℛ).reads.guards false ((ℛ).realPath 100) j) :
    (ℛ).reads.scores false ((ℛ).realPath 100) j <
      (ℛ).reads.scores false ((ℛ).realPath 100) original := by
  have hw := original_release_lead s hs G hG ω hω hb
  rw [action_score,action_score]
  by_cases hjb : j=replacement
  · subst j
    linarith [hw.2]
  · have hrep := qualified_report_content s hs G hG Use.original false false ω 100 j hq
    have hjbg := reportContent_background j hrep hj hjb
    have hjcue := reportContent_ne_cue j hrep false
    have hx := (question_closed_activity_bounds s hs G hG Use.original false false ω hω hb 100
      ⟨by norm_num [delay,questionLength,epsilon],le_rfl⟩).2 j hjbg hjcue
    have hn : 16*innovationAllowance < (1/25 : ℝ) := by norm_num [innovationAllowance,epsilon]
    linarith [hw.1]

theorem original_native_strict
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (c : Bool) (m : ℕ) (t : ℝ) (i : Contents)
    (he : (((ℛ).native horizon c).search m).event = some (t, i)) :
    ∀ j,j ≠ i → 0 ≤ (ℛ).reads.guards c ((ℛ).realPath t) j →
      (ℛ).reads.scores c ((ℛ).realPath t) j < (ℛ).reads.scores c ((ℛ).realPath t) i := by
  have hu : Use.original=Use.original ∨ Use.original=Use.replacement ∨ Use.original=Use.none :=
    Or.inl rfl
  cases c
  · have hcap := native_event_index_cap ((ℛ).native horizon false) he
    rw [action_pause] at hcap
    norm_num [horizon] at hcap
    interval_cases m
    · have h0 := (initial_clocks s hs G hG Use.original false false ω horizon (by norm_num
        [horizon])).2
      have hp := Option.some.inj (he.symm.trans h0)
      have ht : t=0 := congrArg Prod.fst hp
      have hi : i=acknowledgement := congrArg Prod.snd hp
      subst t i
      have hz : (ℛ).realPath 0=preparation := Subtype.ext
        (experiment_initial s hs G hG Use.original false false preparation ω)
      intro j hj hq
      rw [hz] at hq ⊢
      exact prepared_ack_wins s j hj hq
    · have h1 := original_native_answer s hs G hG ω hω hb
      have hp := Option.some.inj (he.symm.trans h1)
      have ht : t=100 := congrArg Prod.fst hp
      have hi : i=original := congrArg Prod.snd hp
      subst t i
      exact original_question_strict s hs G hG ω hω hb
    · have h1 := original_native_answer s hs G hG ω hω hb
      have h2 := (complete_native_ratings s hs G hG Use.original false false ω hω hb hu h1).1
      have hp := Option.some.inj (he.symm.trans h2)
      have ht : t=200 := congrArg Prod.fst hp
      have hi : i=highOne := congrArg Prod.snd hp
      subst t i
      have hw := rating_winner_activity s hs G hG Use.original false false ω hω hb hu false
        (a:=original) (by
        change (((ℛ).native horizon false).search 1).event=some ((200:ℝ)-100,original)
        norm_num
        exact h1)
      intro j hj hq
      have hrep := qualified_report_content s hs G hG Use.original false false ω 200 j hq
      have hsmall := rating_competitors_quiet s hs G hG Use.original false false ω hω hb hu false
        j hrep hj
      rw [action_score,action_score]
      have hn : 5*innovationAllowance < (7/1000:ℝ) := by norm_num [innovationAllowance,epsilon]
      change 7/1000 < (ℛ).x 200 highOne at hw
      change (ℛ).x 200 j ≤ 5*innovationAllowance at hsmall
      linarith
    · have h1 := original_native_answer s hs G hG ω hω hb
      have hh := complete_native_ratings s hs G hG Use.original false false ω hω hb hu h1
      have hp := Option.some.inj (he.symm.trans hh.2)
      have ht : t=300 := congrArg Prod.fst hp
      have hi : i=highTwo := congrArg Prod.snd hp
      subst t i
      have hw := rating_winner_activity s hs G hG Use.original false false ω hω hb hu true
        (a:=highOne) (by
        change (((ℛ).native horizon false).search 2).event=some ((300:ℝ)-100,highOne)
        norm_num
        exact hh.1)
      intro j hj hq
      have hrep := qualified_report_content s hs G hG Use.original false false ω 300 j hq
      have hsmall := rating_competitors_quiet s hs G hG Use.original false false ω hω hb hu true j
        hrep hj
      rw [action_score,action_score]
      have hn : 5*innovationAllowance < (7/1000:ℝ) := by norm_num [innovationAllowance,epsilon]
      change 7/1000 < (ℛ).x 300 highTwo at hw
      change (ℛ).x 300 j ≤ 5*innovationAllowance at hsmall
      linarith
  · have ht0 : 0 ≤ t :=
      (mul_nonneg (Nat.cast_nonneg m) ((ℛ).native horizon true).positive_pause.le).trans
        (native_event_time_lower _ m t i he)
    have htH := (((ℛ).native horizon true).search m).attained t i he |>.2.1
    have ha := complete_focus_prefix_activities s hs G hG Use.original false false ω hω hb hu
      ⟨ht0,htH⟩
      (fun u hui j ↦ complete_native_focus s hs G hG Use.original false false ω hω hb hu u
        ⟨hui.1,hui.2.trans htH⟩ j)
    have hm := focused_event_margin s hs G hG Use.original false false ω hω hb t ⟨ht0,htH⟩
      (by linarith [ha.1]) (fun j hj ↦ by linarith [ha.2 j hj,allowance_pos])
    have hi : i=event := by
      by_contra hne
      have hmax := (((ℛ).native horizon true).search m).maximal t i he event (by linarith [hm.1])
      linarith [hm.2 i hne]
    subst i
    intro j hj _
    linarith [hm.2 j hj]
end
end MindFormal.RetellingSeparation.Symmetric
