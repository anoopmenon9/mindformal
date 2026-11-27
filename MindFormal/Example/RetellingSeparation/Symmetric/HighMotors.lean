import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.QuietBackground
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

theorem high_motor_zero_when_prompt_small
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (hu : use = Use.original ∨ use = Use.replacement ∨ use = Use.none)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) horizon) (i : Contents)
    (hi : i = highOne ∨ i = highTwo) (hz : (ℛ).x t (motorPrompt i) ≤ 1 / 10000) :
    (ℛ).target i t = 0 := by
  have hm : ratingMotor i := by rcases hi with rfl | rfl <;> simp [ratingMotor]
  have hfocus := complete_native_focus s hs G hG use sourceQuery high ω hω hb hu
  have hW := background_cue_prefix s hs G hG use sourceQuery high ω hω hb ht
    (fun u hui j ↦ hfocus u ⟨hui.1,hui.2.trans ht.2⟩ j)
  have hp := background_prediction_envelope s hs G hG use sourceQuery high ω hb t ht i
    (hW t ⟨ht.1,le_rfl⟩ i (ratingMotor_background hm)).le
  rw [initial_inactive_motor ((ℛ).x t) i hm] at hp
  have hbase : motorBase i = event := by
    rcases hi with rfl | rfl <;> norm_num [motorBase,highOne,highTwo]
  rw [hbase] at hp
  have he := activity_sharp_cap s hs G hG use sourceQuery high ω hb t ht event
  have hc := trigger_activity_cap s hs G hG use sourceQuery high ω hω hb hu t ht cue (Or.inl rfl)
  have hu0 := motor_input_zero s hs G hG use sourceQuery high ω hω t ht.1 i hm
  have hq0 : (ℛ).pulse t i = 0 := by rw [hfocus t ht i,ite_eq_right (ratingMotor_background hm).1]
  apply zero_target_of_raw_nonpos s hs G hG use sourceQuery high ω t i
  unfold actualRaw
  rw [hu0,hq0]
  simp only [drive,zero_add,zero_mul,zero_sub]
  have hn : 2*innovationAllowance+10^5*epsilon < (1/100000 : ℝ) := by
    norm_num [innovationAllowance,epsilon]
  linarith

theorem high_motor_before_prompt
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (hu : use = Use.original ∨ use = Use.replacement ∨ use = Use.none)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) horizon) (i : Contents)
    (hi : i = highOne ∨ i = highTwo) (ha : t < triggerStart (motorPrompt i)) :
    (ℛ).x t i ≤ 4*innovationAllowance := by
  have htrig : trigger (motorPrompt i) := by
    rcases hi with rfl | rfl <;>
      norm_num [motorPrompt,trigger,highOne,highTwo,lowOne,promptOne,promptTwo,cue,source]
  apply global_zero_from_start s hs G hG use sourceQuery high ω hb t ht i
    (by rcases hi with rfl | rfl <;>
      norm_num [initialActivity,highOne,highTwo,event,original,replacement,acknowledgement])
  intro u hui
  have huH : u ∈ Icc (0 : ℝ) horizon := ⟨hui.1,hui.2.trans ht.2⟩
  have hz := trigger_activity_before s hs G hG use sourceQuery high ω hω hb hu u huH
    (motorPrompt i) htrig (hui.2.trans_lt ha)
  apply high_motor_zero_when_prompt_small s hs G hG use sourceQuery high ω hω hb hu u huH i hi
  have hn : 4*innovationAllowance < (1/10000 : ℝ) := by norm_num [innovationAllowance,epsilon]
  linarith

theorem high_one_after_washout
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (hu : use = Use.original ∨ use = Use.replacement ∨ use = Use.none)
    (t : ℝ) (ht : t ∈ Icc (203 : ℝ) horizon) : (ℛ).x t highOne ≤ 5*innovationAllowance := by
  apply unit_washout s hs G hG use sourceQuery high ω hb (a := 202) (by norm_num)
    ht.2 (by linarith [ht.1]) highOne
  intro u hui
  have huH : u ∈ Icc (0 : ℝ) horizon := ⟨by linarith [hui.1],hui.2.trans ht.2⟩
  have hq : questionLength < 1 := by norm_num [questionLength,epsilon]
  have hz := trigger_activity_after s hs G hG use sourceQuery high ω hω hb hu u huH.2 promptOne
    (Or.inr (Or.inr (Or.inl rfl))) (by
      norm_num [triggerStop,promptOne,promptTwo,cue,source]
      linarith [hui.1])
  apply high_motor_zero_when_prompt_small s hs G hG use sourceQuery high ω hω hb hu u huH highOne
    (Or.inl rfl)
  have hp : motorPrompt highOne = promptOne := by norm_num [motorPrompt]
  rw [hp]
  have hn : 5*innovationAllowance < (1/10000 : ℝ) := by norm_num [innovationAllowance,epsilon]
  linarith

end
end MindFormal.RetellingSeparation.Symmetric
