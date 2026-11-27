import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.PostDelayPool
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

theorem postdelay_detail_target_upper
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (hu : use = Use.original ∨ use = Use.replacement ∨ use = Use.none)
    {t : ℝ} (ht : t ∈ Icc delay horizon)
    (hq : ∀ u ∈ Icc (0 : ℝ) t, ∀ i, (ℛ).pulse u i = if i = event then 1 else 0)
    (i : Contents) (hi : i = original ∨ i = replacement) : (ℛ).target i t ≤ 3/10 := by
  have ht0 : t ∈ Icc (0 : ℝ) horizon :=
    ⟨(by norm_num [delay,questionLength,epsilon] : (0 : ℝ) ≤ delay).trans ht.1,ht.2⟩
  have hweights := postdelay_regular_cue_weights s hs G hG use sourceQuery high ω hω hb hu ht hq
  have hWi : (ℛ).W t i cue ≤ 191/5 := by
    rcases hi with rfl | rfl <;> rcases hweights with hw | hw <;> linarith [hw.1,hw.2]
  have hx : ∀ k,0 ≤ (ℛ).x t k := fun k ↦ ((ℛ).realPath t).property.1 k
  have hraw := postdelay_detail_raw_upper s hs G hG use sourceQuery high ω hω hb ht hq i hi
  have hwprod := mul_le_mul_of_nonneg_right hWi (hx cue)
  let B := -1+(191/5)*(ℛ).x t cue+8*(ℛ).x t source+10^5*epsilon
  have hr : actualRaw s hs G hG use sourceQuery high ω t i ≤ B := by dsimp only [B]; linarith
  by_cases hB : 0 ≤ B
  · have hJi : J t i ≤ B := max_le hr hB
    have he := postdelay_event_lower s hs G hG use sourceQuery high ω hω hb ht hq
    have hp := pool_pair_lower (J t) (fun k ↦ le_max_right _ _) event i (by
      rcases hi with rfl | rfl <;> norm_num [event,original,replacement])
    have hpos := pool_pos 1 (J t) (by norm_num) (fun k ↦ le_max_right (actualRaw s hs G hG use
      sourceQuery high ω t k) 0)
    have htr := trigger_activity_sum s hs G hG use sourceQuery high ω hω hb ht0 hq
    have hn : 10^5*epsilon < (1/1000 : ℝ) := by norm_num [epsilon]
    have hshare : J t i/pool 1 (J t) ≤ 3/10 := by
      apply (div_le_iff₀ hpos).mpr
      dsimp only [B] at hJi
      linarith [hx cue,hx source,hx promptOne,hx promptTwo]
    rw [target_read]
    exact max_le (by linarith) (by norm_num)
  · have hJ : J t i = 0 := max_eq_right (hr.trans (not_le.mp hB).le)
    rw [target_read]
    norm_num [normalizedTarget,hJ]

theorem postdelay_motor_target_upper
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    {t : ℝ} (ht : t ∈ Icc delay horizon)
    (hq : ∀ u ∈ Icc (0 : ℝ) t, ∀ i, (ℛ).pulse u i = if i = event then 1 else 0)
    (i : Contents) (hi : ratingMotor i) : (ℛ).target i t ≤ 1/20 := by
  have ht0 : t ∈ Icc (0 : ℝ) horizon :=
    ⟨(by norm_num [delay,questionLength,epsilon] : (0 : ℝ) ≤ delay).trans ht.1,ht.2⟩
  have hx : ∀ k,0 ≤ (ℛ).x t k := fun k ↦ ((ℛ).realPath t).property.1 k
  have htr := trigger_activity_sum s hs G hG use sourceQuery high ω hω hb ht0 hq
  have hj := postdelay_motor_J_upper s hs G hG use sourceQuery high ω hω hb ht hq i hi
  have hprompt : (ℛ).x t (motorPrompt i) ≤ (ℛ).x t promptOne+(ℛ).x t promptTwo := by
    unfold motorPrompt
    split_ifs <;> linarith [hx promptOne,hx promptTwo]
  have hn : 10^5*epsilon < (1/1000 : ℝ) := by norm_num [epsilon]
  have hJi : J t i ≤ 1 := by linarith [hx cue,hx source,hx promptOne,hx promptTwo]
  have he := postdelay_event_lower s hs G hG use sourceQuery high ω hω hb ht hq
  have hp := pool_pair_lower (J t) (fun k ↦ le_max_right _ _) event i
    (Ne.symm (ratingMotor_background hi).1)
  have hpos := pool_pos 1 (J t) (by norm_num) (fun k ↦ le_max_right (actualRaw s hs G hG use
    sourceQuery high ω t k) 0)
  have hshare : J t i/pool 1 (J t) ≤ 1/20 := by
    apply (div_le_iff₀ hpos).mpr
    linarith [hx cue]
  rw [target_read]
  exact max_le (by linarith) (by norm_num)

theorem postdelay_other_target_upper
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (hu : use = Use.original ∨ use = Use.replacement ∨ use = Use.none)
    {t : ℝ} (ht : t ∈ Icc delay horizon)
    (hq : ∀ u ∈ Icc (0 : ℝ) t, ∀ i, (ℛ).pulse u i = if i = event then 1 else 0)
    (i : Contents) (hi : i ≠ event) : (ℛ).target i t ≤ 63/200 := by
  by_cases hd : i = original ∨ i = replacement
  · linarith [postdelay_detail_target_upper s hs G hG use sourceQuery high ω hω hb hu ht hq i hd]
  have hibg : background i := ⟨hi,not_or.mp hd⟩
  by_cases hm : ratingMotor i
  · linarith [postdelay_motor_target_upper s hs G hG use sourceQuery high ω hω hb ht hq i hm]
  by_cases htr : trigger i
  · have hh := Finset.single_le_sum (fun k (_ : k ∈ triggers) ↦ ((ℛ).target_bounds k t).1)
      ((mem_triggers i).mpr htr)
    exact hh.trans (postdelay_trigger_targets s hs G hG use sourceQuery high ω hω hb ht hq)
  · have hc : i ≠ calendarChoice sourceQuery t := by
      rintro rfl
      exact htr (calendarChoice_trigger sourceQuery t)
    have hJ := postdelay_nonmotor_off s hs G hG use sourceQuery high ω hω hb ht hq i hibg hm hc
    rw [target_read]
    norm_num [normalizedTarget,hJ]

end
end MindFormal.RetellingSeparation.Symmetric
