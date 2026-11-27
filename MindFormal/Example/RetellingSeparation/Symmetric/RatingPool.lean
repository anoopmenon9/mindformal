import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.RatingRaw
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.RetellingSeparation.Symmetric
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω]
variable (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
  (hG : CompletedEquationGround G) (use : Use) (sourceQuery high : Bool) (ω : Ω)
local notation "ℰ" => experiment s hs G hG use sourceQuery high preparation
local notation "ℛ" => StateExperiment.supportHistory ℰ ω
local notation "J" => transformed s hs G hG use sourceQuery high ω

theorem reading_low_J_zero
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (hu : use = Use.original ∨ use = Use.replacement ∨ use = Use.none)
    (t : ℝ) (ht : t ∈ Icc (102 : ℝ) horizon) (i : Contents)
    (hi : i = lowOne ∨ i = lowTwo) : J t i = 0 := by
  have hm : ratingMotor i := by rcases hi with rfl | rfl <;> simp [ratingMotor]
  have ht0 : t ∈ Icc (0 : ℝ) horizon := ⟨by linarith [ht.1],ht.2⟩
  have hr := (abs_lt.mp (rating_motor_raw s hs G hG use sourceQuery high ω hω hb hu t ht i hm)).2
  have hbase : motorBase i = rival := by
    rcases hi with rfl | rfl <;> norm_num [motorBase,lowOne,lowTwo,highOne,highTwo]
  rw [hbase] at hr
  have htrig : trigger (motorPrompt i) := by
    rcases hi with rfl | rfl <;>
      norm_num [motorPrompt,trigger,lowOne,lowTwo,highOne,promptOne,promptTwo,cue,source]
  have hp := trigger_activity_cap s hs G hG use sourceQuery high ω hω hb hu t ht0 (motorPrompt i)
    htrig
  have hv := rival_activity_small s hs G hG use sourceQuery high ω hω hb hu t ht0
  have hn : 4*innovationAllowance+errorBudget/2 < (1/100 : ℝ) := by
    norm_num [innovationAllowance,errorBudget,epsilon]
  change max (actualRaw s hs G hG use sourceQuery high ω t i) 0 = 0
  exact max_eq_right (by linarith)

theorem reading_high_J_upper
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (hu : use = Use.original ∨ use = Use.replacement ∨ use = Use.none)
    (t : ℝ) (ht : t ∈ Icc (102 : ℝ) horizon) (i : Contents)
    (hi : i = highOne ∨ i = highTwo) : J t i ≤ 1 := by
  have hm : ratingMotor i := by rcases hi with rfl | rfl <;> simp [ratingMotor]
  have ht0 : t ∈ Icc (0 : ℝ) horizon := ⟨by linarith [ht.1],ht.2⟩
  have hr := (abs_lt.mp (rating_motor_raw s hs G hG use sourceQuery high ω hω hb hu t ht i hm)).2
  have hbase : motorBase i = event := by
    rcases hi with rfl | rfl <;> norm_num [motorBase,highOne,highTwo]
  rw [hbase] at hr
  have htrig : trigger (motorPrompt i) := by
    rcases hi with rfl | rfl <;>
      norm_num [motorPrompt,trigger,highOne,highTwo,lowOne,promptOne,promptTwo,cue,source]
  have hp := trigger_activity_cap s hs G hG use sourceQuery high ω hω hb hu t ht0 (motorPrompt i)
    htrig
  have he := activity_sharp_cap s hs G hG use sourceQuery high ω hb t ht0 event
  have hn : 2*innovationAllowance+errorBudget/2 < (1/100 : ℝ) := by
    norm_num [innovationAllowance,errorBudget,epsilon]
  change max (actualRaw s hs G hG use sourceQuery high ω t i) 0 ≤ 1
  exact max_le (by linarith) (by norm_num)

theorem reading_detail_J_zero
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (hu : use = Use.original ∨ use = Use.replacement ∨ use = Use.none)
    (t : ℝ) (ht : t ∈ Icc (102 : ℝ) horizon) (i : Contents)
    (hi : i = original ∨ i = replacement) : J t i = 0 := by
  have hfocus := complete_native_focus s hs G hG use sourceQuery high ω hω hb hu
  have ht0 : t ∈ Icc (0 : ℝ) horizon := ⟨by linarith [ht.1],ht.2⟩
  have hd : delay ≤ t := by
    have hh : delay < (100 : ℝ) := by norm_num [delay,questionLength,epsilon]
    linarith [ht.1]
  have he := detail_drive_after_delay s hs G hG use sourceQuery high ω hω t hd (hfocus t ht0) i hi
  change drive ((ℛ).input t i) ((ℛ).pulse t i) (mindValue ((ℛ).state t) i) = 0 at he
  have hp := (abs_lt.mp (core_reading_prediction s hs G hG use sourceQuery high ω hω hb hu t ht i
    (Or.inr hi))).2
  have hn : errorBudget/100 < (1 : ℝ) := by norm_num [errorBudget,epsilon]
  change max (actualRaw s hs G hG use sourceQuery high ω t i) 0 = 0
  apply max_eq_right
  unfold actualRaw
  rw [he]
  linarith

theorem rating_pool_upper
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (hu : use = Use.original ∨ use = Use.replacement ∨ use = Use.none)
    (second : Bool) {a : Contents}
    (he : (((ℛ).native horizon false).search (ratingIndex second - 1)).event =
      some (ratingTime second - 100, a))
    (t : ℝ) (ht : t ∈ Icc (ratingTime second - questionLength) (ratingTime second)) :
    pool 1 (J t) < 35 := by
  have hphase := rating_phase_bounds second ht
  have ht102 : t ∈ Icc (102 : ℝ) horizon := ⟨by linarith [hphase.1],hphase.2.1⟩
  have ht0 : t ∈ Icc (0 : ℝ) horizon := ⟨by linarith [hphase.1],hphase.2.1⟩
  have hfocus := complete_native_focus s hs G hG use sourceQuery high ω hω hb hu
  have hq : ∀ u ∈ Icc (0 : ℝ) t,∀ i,(ℛ).pulse u i = if i = event then 1 else 0 :=
    fun u hui i ↦ hfocus u ⟨hui.1,hui.2.trans hphase.2.1⟩ i
  have hE := (rating_event_J s hs G hG use sourceQuery high ω hω hb hu t ht102).2
  have hP := (rating_prompt_J s hs G hG use sourceQuery high ω hω hb hu second he t ht).2
  have hbudget : errorBudget < (1/10 : ℝ) := by norm_num [errorBudget,epsilon]
  let B := fun i : Contents ↦ if i = event then (211/10 : ℝ)
    else if i = ratingPrompt second then 91/10 else if i = highOne ∨ i = highTwo then 1 else 0
  have hpoint (i : Contents) : J t i ≤ B i := by
    by_cases hiE : i = event
    · simp only [B,ite_eq_left hiE]
      simpa only [hiE] using hE
    by_cases hiP : i = ratingPrompt second
    · simp only [B,ite_eq_right hiE,ite_eq_left hiP]
      rw [hiP]
      linarith
    by_cases hiH : i = highOne ∨ i = highTwo
    · simp only [B,ite_eq_right hiE,ite_eq_right hiP,ite_eq_left hiH]
      exact reading_high_J_upper s hs G hG use sourceQuery high ω hω hb hu t ht102 i hiH
    simp only [B,ite_eq_right hiE,ite_eq_right hiP,ite_eq_right hiH]
    by_cases hiL : i = lowOne ∨ i = lowTwo
    · exact (reading_low_J_zero s hs G hG use sourceQuery high ω hω hb hu t ht102 i hiL).le
    by_cases hid : i = original ∨ i = replacement
    · exact (reading_detail_J_zero s hs G hG use sourceQuery high ω hω hb hu t ht102 i hid).le
    have hibg : background i := ⟨hiE,not_or.mp hid⟩
    have hinm : ¬ratingMotor i := by unfold ratingMotor; tauto
    have hic : i ≠ calendarChoice sourceQuery t := by rwa [rating_calendar_choice sourceQuery
      second ht]
    exact (postdelay_nonmotor_off s hs G hG use sourceQuery high ω hω hb
      ⟨hphase.2.2.le,hphase.2.1⟩ hq i hibg hinm hic).le
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦ hpoint i)
  have hB : (∑ i,B i) = 161/5 := by
    cases second <;> norm_num
      [B,Fin.sum_univ_succ,ratingPrompt,event,promptOne,promptTwo,highOne,highTwo]
  unfold pool
  rw [hB] at hsum
  linarith

end
end MindFormal.RetellingSeparation.Symmetric
