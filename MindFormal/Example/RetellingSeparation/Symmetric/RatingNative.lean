import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.RatingTargets
import MindFormal.Run.RetellingSeparation.NativeRelease
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.RetellingSeparation.Symmetric
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω]
variable (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
  (hG : CompletedEquationGround G) (use : Use) (sourceQuery high : Bool) (ω : Ω)
local notation "ℰ" => experiment s hs G hG use sourceQuery high preparation
local notation "ℛ" => StateExperiment.supportHistory ℰ ω

theorem rating_competitors_quiet
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (hu : use = Use.original ∨ use = Use.replacement ∨ use = Use.none)
    (second : Bool) (i : Contents) (hi : reportContent i) (hne : i ≠ ratingHigh second) :
    (ℛ).x (ratingTime second) i ≤ 5*innovationAllowance := by
  have htH : ratingTime second ≤ horizon := by cases second <;> norm_num [ratingTime,horizon]
  have ht0 : 0 ≤ ratingTime second := by cases second <;> norm_num [ratingTime]
  have htn : 103 ≤ ratingTime second := by cases second <;> norm_num [ratingTime]
  have hsmall : 4*innovationAllowance ≤ 5*innovationAllowance := by linarith [allowance_pos]
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact acknowledgement_after_washout s hs G hG use sourceQuery high ω hω hb hu _
      ⟨by linarith,htH⟩
  · exact details_after_washout s hs G hG use sourceQuery high ω hω hb hu _ ⟨htn,htH⟩ original
      (Or.inl rfl)
  · exact details_after_washout s hs G hG use sourceQuery high ω hω hb hu _ ⟨htn,htH⟩ replacement
      (Or.inr rfl)
  · cases second with
    | false => exact (hne rfl).elim
    | true =>
        exact high_one_after_washout s hs G hG use sourceQuery high ω hω hb hu _
          ⟨by norm_num [ratingTime],htH⟩
  · exact (low_motor_activity_small s hs G hG use sourceQuery high ω hω hb hu _ ⟨ht0,htH⟩ lowOne
      (Or.inl rfl)).trans hsmall
  · cases second with
    | true => exact (hne rfl).elim
    | false =>
      apply (high_motor_before_prompt s hs G hG use sourceQuery high ω hω hb hu _
        ⟨ht0,htH⟩ highTwo (Or.inr rfl) ?_).trans hsmall
      have hq : questionLength < 1 := by norm_num [questionLength,epsilon]
      norm_num [ratingTime, motorPrompt, triggerStart, highOne, highTwo, lowOne, promptOne,
        promptTwo, cue, source]
      linarith
  · exact (low_motor_activity_small s hs G hG use sourceQuery high ω hω hb hu _ ⟨ht0,htH⟩ lowTwo
      (Or.inr rfl)).trans hsmall

theorem rating_winner_activity
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (hu : use = Use.original ∨ use = Use.replacement ∨ use = Use.none)
    (second : Bool) {a : Contents}
    (he : (((ℛ).native horizon false).search (ratingIndex second - 1)).event =
      some (ratingTime second - 100, a)) :
    7/1000 < (ℛ).x (ratingTime second) (ratingHigh second) := by
  let cut := ratingTime second-questionLength+10*epsilon
  have htH : ratingTime second ≤ horizon := by cases second <;> norm_num [ratingTime,horizon]
  have hq : questionLength < 1 := by norm_num [questionLength,epsilon]
  have hcut0 : 0 ≤ cut := by
    dsimp only [cut]
    cases second <;> norm_num [ratingTime] <;> linarith [epsilon_pos]
  have hcut : cut < ratingTime second := by
    dsimp only [cut]
    norm_num [questionLength,epsilon]
    linarith
  have hf := activity_floor_endpoint (ℛ) (ratingHigh second) hcut0 hcut (lo := 1/125)
    (by norm_num) (by norm_num) allowance_pos.le
    (fun u hui ↦ hb u.toNNReal (Real.toNNReal_le_iff_le_coe.mpr (hui.2.trans htH)) _)
    (fun u hui ↦ rating_high_target_floor s hs G hG use sourceQuery high ω hω hb hu second he u
      ⟨hui.1,hui.2.le⟩)
  change 1/125-(1/125)*Real.exp (-(ℛ).data.activity.ν*(ratingTime second-cut))-
    4*innovationAllowance ≤ (ℛ).x (ratingTime second) (ratingHigh second) at hf
  have hex := exp_neg_ten (a := (ℛ).data.activity.ν*(ratingTime second-cut)) (by
    change 10 ≤ ((10^20 : ℚ) : ℝ)*(ratingTime second-cut)
    dsimp only [cut]
    norm_num [questionLength,epsilon]
    ring_nf
    norm_num)
  norm_num at hex
  rw [← neg_mul] at hex
  have hm := mul_le_mul_of_nonneg_left hex (by norm_num : (0 : ℝ) ≤ 1/125)
  have hn : 4*innovationAllowance < (1/100000 : ℝ) := by norm_num [innovationAllowance,epsilon]
  linarith

/-- V selects the unique prepared high response at its actual release.
Every other eligible output is included, and the incoming state is continuous. -/
theorem rating_native_answer
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (hu : use = Use.original ∨ use = Use.replacement ∨ use = Use.none)
    (second : Bool) {a : Contents}
    (he : (((ℛ).native horizon false).search (ratingIndex second - 1)).event =
      some (ratingTime second - 100, a)) :
    (((ℛ).native horizon false).search (ratingIndex second)).event =
      some (ratingTime second,ratingHigh second) := by
  have hrel := ((ℛ).native horizon false).next_release (ratingIndex second-1) _ a he
  have hind : ratingIndex second-1+1 = ratingIndex second := by cases second <;> decide
  simp only [hind,action_pause,sub_add_cancel] at hrel
  have hwin := rating_winner_activity s hs G hG use sourceQuery high ω hω hb hu second he
  have hrep : reportContent (ratingHigh second) := by cases second <;> simp
    [ratingHigh,reportContent]
  apply event_at_release _ hrel (by cases second <;> norm_num [ratingTime,horizon]) (ratingHigh
    second)
  · rw [action_guard,ite_eq_left hrep]
    linarith
  · intro i hi hqual
    have hrepI := qualified_report_content s hs G hG use sourceQuery high ω (ratingTime second) i
      hqual
    have hquiet := rating_competitors_quiet s hs G hG use sourceQuery high ω hω hb hu second i
      hrepI hi
    rw [action_score,action_score]
    have hn : 5*innovationAllowance < (7/1000 : ℝ) := by norm_num [innovationAllowance,epsilon]
    linarith

theorem complete_native_ratings
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (hu : use = Use.original ∨ use = Use.replacement ∨ use = Use.none)
    {a : Contents} (he : (((ℛ).native horizon false).search 1).event = some (100, a)) :
    (((ℛ).native horizon false).search 2).event = some (200,highOne) ∧
      (((ℛ).native horizon false).search 3).event = some (300,highTwo) := by
  have h1 := rating_native_answer s hs G hG use sourceQuery high ω hω hb hu false (a := a)
    (by
      change (((ℛ).native horizon false).search 1).event = some ((200 : ℝ)-100,a)
      norm_num
      exact he)
  have h1' : (((ℛ).native horizon false).search 2).event = some (200,highOne) := by
    simpa [ratingIndex,ratingTime,ratingHigh] using h1
  have h2 := rating_native_answer s hs G hG use sourceQuery high ω hω hb hu true (a := highOne)
    (by
      change (((ℛ).native horizon false).search 2).event = some ((300 : ℝ)-100,highOne)
      norm_num
      exact h1')
  exact ⟨h1',by simpa [ratingIndex,ratingTime,ratingHigh] using h2⟩

end
end MindFormal.RetellingSeparation.Symmetric
