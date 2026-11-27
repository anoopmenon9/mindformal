import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.TriggerActivities
import MindFormal.Example.RetellingSeparation.Symmetric.PostDelayWeights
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

theorem core_prediction_after_delay
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) horizon) (i : Contents)
    (hi : i = event ∨ i = original ∨ i = replacement) :
    (∑ k,(ℛ).W t i k*(ℛ).x t k) ≤
      (ℛ).W t i cue*(ℛ).x t cue+8*(ℛ).x t source+10^5*epsilon := by
  have hQ := (abs_le.mp (core_remainder_bound s hs G hG use sourceQuery high ω hb t ht i hi)).2
  have hx := activity_cap s hs G hG use sourceQuery high ω hb t ht
  have hw := (all_relations_bound s hs G hG use sourceQuery high ω hb t ht i cue).le
  have hε0 : 0 ≤ epsilon*((ℛ).x t original+(ℛ).x t replacement) := by
    positivity [epsilon_pos,(hx original).1,(hx replacement).1]
  have hp := mul_le_mul_of_nonneg_right ((le_abs_self _).trans hw) hε0
  have hn : 40420*epsilon+100*innovationAllowance < 10^5*epsilon := by
    norm_num [epsilon,innovationAllowance]
  rw [prediction_reduction]
  nlinarith [(hx original).2,(hx replacement).2,epsilon_pos]

theorem postdelay_detail_raw_upper
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    {t : ℝ} (ht : t ∈ Icc delay horizon)
    (hq : ∀ u ∈ Icc (0 : ℝ) t, ∀ i, (ℛ).pulse u i = if i = event then 1 else 0)
    (i : Contents) (hi : i = original ∨ i = replacement) :
    actualRaw s hs G hG use sourceQuery high ω t i ≤
      -1+(ℛ).W t i cue*(ℛ).x t cue+8*(ℛ).x t source+10^5*epsilon := by
  have ht0 : t ∈ Icc (0 : ℝ) horizon :=
    ⟨(by norm_num [delay,questionLength,epsilon] : (0 : ℝ) ≤ delay).trans ht.1,ht.2⟩
  have hp := core_prediction_after_delay s hs G hG use sourceQuery high ω hb ht0 i (Or.inr hi)
  have hd := detail_drive_after_delay s hs G hG use sourceQuery high ω hω t ht.1
    (hq t ⟨ht0.1,le_rfl⟩) i hi
  change drive ((ℛ).input t i) ((ℛ).pulse t i) (mindValue ((ℛ).state t) i) = 0 at hd
  unfold actualRaw
  rw [hd]
  linarith

theorem postdelay_motor_J_upper
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    {t : ℝ} (ht : t ∈ Icc delay horizon)
    (hq : ∀ u ∈ Icc (0 : ℝ) t, ∀ i, (ℛ).pulse u i = if i = event then 1 else 0)
    (i : Contents) (hi : ratingMotor i) :
    J t i ≤ 3*(ℛ).x t (motorPrompt i)+(1/500)*(ℛ).x t cue+10^5*epsilon := by
  have ht0 : t ∈ Icc (0 : ℝ) horizon :=
    ⟨(by norm_num [delay,questionLength,epsilon] : (0 : ℝ) ≤ delay).trans ht.1,ht.2⟩
  have hibg := ratingMotor_background hi
  have hw := (background_cue_prefix s hs G hG use sourceQuery high ω hω hb ht0 hq t
    ⟨ht0.1,le_rfl⟩ i hibg).le
  have hp := background_prediction_envelope s hs G hG use sourceQuery high ω hb t ht0 i hw
  rw [initial_inactive_motor ((ℛ).x t) i hi] at hp
  have hx := activity_sharp_cap s hs G hG use sourceQuery high ω hb t ht0 (motorBase i)
  have hu := motor_input_zero s hs G hG use sourceQuery high ω hω t ht0.1 i hi
  have hq0 : (ℛ).pulse t i = 0 := by rw [hq t ⟨ht0.1,le_rfl⟩ i,ite_eq_right hibg.1]
  have hn : 2*innovationAllowance < (1/1000 : ℝ) := by norm_num [innovationAllowance,epsilon]
  change max (actualRaw s hs G hG use sourceQuery high ω t i) 0 ≤ _
  apply max_le
  · unfold actualRaw
    rw [hu,hq0]
    simp only [drive,zero_add,zero_mul,zero_sub]
    linarith
  · positivity [epsilon_pos,((ℛ).realPath t).property.1 cue,((ℛ).realPath t).property.1
      (motorPrompt i)]

theorem postdelay_pool_upper
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (hu : use = Use.original ∨ use = Use.replacement ∨ use = Use.none)
    {t : ℝ} (ht : t ∈ Icc delay horizon)
    (hq : ∀ u ∈ Icc (0 : ℝ) t, ∀ i, (ℛ).pulse u i = if i = event then 1 else 0) :
    pool 1 (J t) ≤ 11011/1000+J t event+(5801/125)*(ℛ).x t cue+
      16*(ℛ).x t source+6*((ℛ).x t promptOne+(ℛ).x t promptTwo) := by
  let q := calendarChoice sourceQuery t
  let B := fun i : Contents ↦ if i = event then J t event else
    if i = original then J t original else if i = replacement then J t replacement else
    if i = q then J t q else if ratingMotor i then
      3*(ℛ).x t (motorPrompt i)+(1/500)*(ℛ).x t cue+10^5*epsilon else 0
  have hbound : ∀ i,J t i ≤ B i := by
    intro i
    by_cases he : i = event
    · simp [B,he]
    by_cases hd : i = original
    · simp only [B,ite_eq_right he,ite_eq_left hd]
      rw [hd]
    by_cases hbb : i = replacement
    · simp only [B,ite_eq_right he,ite_eq_right hd,ite_eq_left hbb]
      rw [hbb]
    by_cases hc : i = q
    · simp only [B,ite_eq_right he,ite_eq_right hd,ite_eq_right hbb,ite_eq_left hc]
      rw [hc]
    by_cases hm : ratingMotor i
    · simp only [B,ite_eq_right he,ite_eq_right hd,ite_eq_right hbb,ite_eq_right hc,ite_eq_left hm]
      exact postdelay_motor_J_upper s hs G hG use sourceQuery high ω hω hb ht hq i hm
    · simp only [B,ite_eq_right he,ite_eq_right hd,ite_eq_right hbb,ite_eq_right hc,ite_eq_right hm]
      exact le_of_eq (postdelay_nonmotor_off s hs G hG use sourceQuery high ω hω hb ht hq i
        ⟨he,hd,hbb⟩ hm hc)
  have hsum : (∑ i,B i) = J t event+J t original+J t replacement+J t q+
      6*((ℛ).x t promptOne+(ℛ).x t promptTwo)+(1/125)*(ℛ).x t cue+4*10^5*epsilon := by
    have hqt : trigger q := calendarChoice_trigger sourceQuery t
    rcases hqt with hq0 | hq0 | hq0 | hq0 <;>
      norm_num [B,hq0,Fin.sum_univ_succ,ratingMotor,motorPrompt,
        event,original,replacement,cue,source,promptOne,promptTwo,highOne,lowOne,highTwo,lowTwo]
          <;> ring
  have hSumLe := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦ hbound i)
  rw [hsum] at hSumLe
  have hx : ∀ i,0 ≤ (ℛ).x t i := fun i ↦ ((ℛ).realPath t).property.1 i
  have hd := postdelay_detail_raw_upper s hs G hG use sourceQuery high ω hω hb ht hq original
    (Or.inl rfl)
  have hbb := postdelay_detail_raw_upper s hs G hG use sourceQuery high ω hω hb ht hq replacement
    (Or.inr rfl)
  have hweights := postdelay_regular_cue_weights s hs G hG use sourceQuery high ω hω hb hu ht hq
  have hJ (i : Contents) (hr : actualRaw s hs G hG use sourceQuery high ω t i ≤
      -1+(ℛ).W t i cue*(ℛ).x t cue+8*(ℛ).x t source+10^5*epsilon)
      (A : ℝ) (hA : 0 ≤ A) (hW : (ℛ).W t i cue ≤ A) :
      J t i ≤ A*(ℛ).x t cue+8*(ℛ).x t source+10^5*epsilon := by
    have hp := mul_le_mul_of_nonneg_right hW (hx cue)
    change max (actualRaw s hs G hG use sourceQuery high ω t i) 0 ≤ _
    apply max_le (by linarith)
    positivity [hA,hx cue,hx source,epsilon_pos]
  have hdetails : J t original+J t replacement ≤
      (232/5)*(ℛ).x t cue+16*(ℛ).x t source+2*10^5*epsilon := by
    rcases hweights with hw | hw
    · linarith [hJ original hd (191/5) (by norm_num) hw.1,
        hJ replacement hbb (41/5) (by norm_num) hw.2]
    · linarith [hJ original hd (41/5) (by norm_num) hw.1,
        hJ replacement hbb (191/5) (by norm_num) hw.2]
  have hqJ := postdelay_choice_upper s hs G hG use sourceQuery high ω hω hb ht hq
  have hn : 6*10^5*epsilon < (1/1000 : ℝ) := by norm_num [epsilon]
  unfold pool
  dsimp only [q] at *
  linarith

theorem postdelay_event_target
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (hu : use = Use.original ∨ use = Use.replacement ∨ use = Use.none)
    {t : ℝ} (ht : t ∈ Icc delay horizon)
    (hq : ∀ u ∈ Icc (0 : ℝ) t, ∀ i, (ℛ).pulse u i = if i = event then 1 else 0) :
    12/25 ≤ (ℛ).target event t := by
  have hp := postdelay_pool_upper s hs G hG use sourceQuery high ω hω hb hu ht hq
  have he := postdelay_event_lower s hs G hG use sourceQuery high ω hω hb ht hq
  have ht0 : t ∈ Icc (0 : ℝ) horizon :=
    ⟨(by norm_num [delay,questionLength,epsilon] : (0 : ℝ) ≤ delay).trans ht.1,ht.2⟩
  have htr := trigger_activity_sum s hs G hG use sourceQuery high ω hω hb ht0 hq
  have hx : ∀ i,0 ≤ (ℛ).x t i := fun i ↦ ((ℛ).realPath t).property.1 i
  have hpos := pool_pos 1 (J t) (by norm_num) (fun i ↦ le_max_right (actualRaw s hs G hG use
    sourceQuery high ω t i) 0)
  have hshare : 481/1000 ≤ J t event/pool 1 (J t) := by
    apply (le_div_iff₀ hpos).mpr
    linarith [hx cue,hx source,hx promptOne,hx promptTwo]
  rw [target_read]
  exact (by linarith : (12/25 : ℝ) ≤ J t event/pool 1 (J t)-1/1000).trans (le_max_left _ _)

end
end MindFormal.RetellingSeparation.Symmetric
