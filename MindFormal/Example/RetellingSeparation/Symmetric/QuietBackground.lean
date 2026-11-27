import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.Washout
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

set_option maxHeartbeats 400000 in
-- Exact rational estimates and finite content cases need this elaboration budget.
theorem global_zero_from_start
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) horizon)
    (i : Contents) (hi : initialActivity i = 0)
    (hT : ∀ u ∈ Icc (0 : ℝ) t, (ℛ).target i u = 0) : (ℛ).x t i ≤ 4*innovationAllowance := by
  have hh := zero_target_restart_tight (ℛ) i (a := 0) le_rfl ht.1 allowance_pos.le
    (fun u hui ↦ hT u ⟨hui.1.le,hui.2⟩)
    (fun u hui ↦ hb u.toNNReal (Real.toNNReal_le_iff_le_coe.mpr (hui.2.trans ht.2)) _)
  rw [experiment_initial] at hh
  change (ℛ).x t i ≤ initialActivity i*Real.exp _+4*innovationAllowance at hh
  simpa only [hi,zero_mul,zero_add] using hh

set_option maxHeartbeats 400000 in
-- Exact rational estimates and finite content cases need this elaboration budget.
theorem silent_nonmotor_target
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (hu : use = Use.original ∨ use = Use.replacement ∨ use = Use.none) (t : ℝ) (ht : t ∈ Icc (0 :
      ℝ) horizon)
    (i : Contents) (hi : background i) (hm : ¬ratingMotor i) (hn : ¬trigger i) :
    (ℛ).target i t = 0 := by
  have hfocus := complete_native_focus s hs G hG use sourceQuery high ω hω hb hu
  have hq : ∀ u ∈ Icc (0 : ℝ) t,∀ j,(ℛ).pulse u j = if j = event then 1 else 0 :=
    fun u hui j ↦ hfocus u ⟨hui.1,hui.2.trans ht.2⟩ j
  by_cases hD : t < delay
  · exact delay_background_zero_target s hs G hG use sourceQuery high ω hω hb ht.1 hD hq t
      ⟨ht.1,le_rfl⟩ i hi
  · have hc : i ≠ calendarChoice sourceQuery t := by
      intro he
      exact hn (he ▸ calendarChoice_trigger sourceQuery t)
    have hz := postdelay_nonmotor_off s hs G hG use sourceQuery high ω hω hb
      ⟨not_lt.mp hD,ht.2⟩ hq i hi hm hc
    rw [target_read]
    norm_num [normalizedTarget,hz]

set_option maxHeartbeats 400000 in
-- Exact rational estimates and finite content cases need this elaboration budget.
theorem rival_activity_small
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (hu : use = Use.original ∨ use = Use.replacement ∨ use = Use.none) (t : ℝ) (ht : t ∈ Icc (0 :
      ℝ) horizon) :
    (ℛ).x t rival ≤ 4*innovationAllowance := by
  apply global_zero_from_start s hs G hG use sourceQuery high ω hb t ht rival
    (by norm_num [initialActivity,rival,event,original,replacement,acknowledgement])
  intro u hui
  exact silent_nonmotor_target s hs G hG use sourceQuery high ω hω hb hu u
    ⟨hui.1,hui.2.trans ht.2⟩ rival
    (by norm_num [background,rival,event,original,replacement])
    (by norm_num [ratingMotor,rival,highOne,lowOne,highTwo,lowTwo])
    (by norm_num [trigger,rival,cue,source,promptOne,promptTwo])

set_option maxHeartbeats 400000 in
-- Exact rational estimates and finite content cases need this elaboration budget.
theorem acknowledgement_after_washout
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (hu : use = Use.original ∨ use = Use.replacement ∨ use = Use.none) (t : ℝ) (ht : t ∈ Icc (1 :
      ℝ) horizon) :
    (ℛ).x t acknowledgement ≤ 5*innovationAllowance := by
  apply unit_washout s hs G hG use sourceQuery high ω hb (a := 0) le_rfl ht.2 (by linarith [ht.1])
    acknowledgement
  intro u hui
  exact silent_nonmotor_target s hs G hG use sourceQuery high ω hω hb hu u
    ⟨hui.1.le,hui.2.trans ht.2⟩ acknowledgement
    (by norm_num [background,acknowledgement,event,original,replacement])
    (by norm_num [ratingMotor,acknowledgement,highOne,lowOne,highTwo,lowTwo])
    (by norm_num [trigger,acknowledgement,cue,source,promptOne,promptTwo])

set_option maxHeartbeats 400000 in
-- Exact rational estimates and finite content cases need this elaboration budget.
theorem trigger_activity_cap
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (hu : use = Use.original ∨ use = Use.replacement ∨ use = Use.none) (t : ℝ) (ht : t ∈ Icc (0 :
      ℝ) horizon)
    (i : Contents) (hi : trigger i) : (ℛ).x t i < 8/25 := by
  have hfocus := complete_native_focus s hs G hG use sourceQuery high ω hω hb hu
  have hh := trigger_activity_sum s hs G hG use sourceQuery high ω hω hb ht
    (fun u hui j ↦ hfocus u ⟨hui.1,hui.2.trans ht.2⟩ j)
  have h0 (j : Contents) : 0 ≤ (ℛ).x t j := ((ℛ).realPath t).property.1 j
  rcases hi with rfl | rfl | rfl | rfl <;>
    linarith [h0 cue,h0 source,h0 promptOne,h0 promptTwo]

set_option maxHeartbeats 400000 in
-- Exact rational estimates and finite content cases need this elaboration budget.
theorem low_motor_zero_target
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (hu : use = Use.original ∨ use = Use.replacement ∨ use = Use.none) (t : ℝ) (ht : t ∈ Icc (0 :
      ℝ) horizon)
    (i : Contents) (hi : i = lowOne ∨ i = lowTwo) : (ℛ).target i t = 0 := by
  have hm : ratingMotor i := by rcases hi with rfl | rfl <;> simp [ratingMotor]
  have hfocus := complete_native_focus s hs G hG use sourceQuery high ω hω hb hu
  have hW := background_cue_prefix s hs G hG use sourceQuery high ω hω hb ht
    (fun u hui j ↦ hfocus u ⟨hui.1,hui.2.trans ht.2⟩ j)
  have hp := background_prediction_envelope s hs G hG use sourceQuery high ω hb t ht i
    (hW t ⟨ht.1,le_rfl⟩ i (ratingMotor_background hm)).le
  rw [initial_inactive_motor ((ℛ).x t) i hm] at hp
  have hb0 : motorBase i = rival := by
    rcases hi with rfl | rfl <;> norm_num [motorBase,lowOne,lowTwo,highOne,highTwo]
  rw [hb0] at hp
  have hptrig : trigger (motorPrompt i) := by
    rcases hi with rfl | rfl <;>
      norm_num [motorPrompt,trigger,lowOne,lowTwo,highOne,promptOne,promptTwo,cue,source]
  have hc := trigger_activity_cap s hs G hG use sourceQuery high ω hω hb hu t ht cue (Or.inl rfl)
  have hpr := trigger_activity_cap s hs G hG use sourceQuery high ω hω hb hu t ht (motorPrompt i)
    hptrig
  have hr := rival_activity_small s hs G hG use sourceQuery high ω hω hb hu t ht
  have hu0 := motor_input_zero s hs G hG use sourceQuery high ω hω t ht.1 i hm
  have hq0 : (ℛ).pulse t i = 0 := by rw [hfocus t ht i,ite_eq_right (ratingMotor_background hm).1]
  apply zero_target_of_raw_nonpos s hs G hG use sourceQuery high ω t i
  unfold actualRaw
  rw [hu0,hq0]
  simp only [drive,zero_add,zero_mul,zero_sub]
  have hn : 4*innovationAllowance+10^5*epsilon < (1/100 : ℝ) := by
    norm_num [innovationAllowance,epsilon]
  linarith

set_option maxHeartbeats 400000 in
-- Exact rational estimates and finite content cases need this elaboration budget.
theorem low_motor_activity_small
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (hu : use = Use.original ∨ use = Use.replacement ∨ use = Use.none) (t : ℝ) (ht : t ∈ Icc (0 :
      ℝ) horizon)
    (i : Contents) (hi : i = lowOne ∨ i = lowTwo) : (ℛ).x t i ≤ 4*innovationAllowance := by
  apply global_zero_from_start s hs G hG use sourceQuery high ω hb t ht i
    (by rcases hi with rfl | rfl <;>
      norm_num [initialActivity,lowOne,lowTwo,event,original,replacement,acknowledgement])
  exact fun u hui ↦ low_motor_zero_target s hs G hG use sourceQuery high ω hω hb hu u
    ⟨hui.1,hui.2.trans ht.2⟩ i hi

set_option maxHeartbeats 400000 in
-- Exact rational estimates and finite content cases need this elaboration budget.
theorem complete_confidence_margin
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (hu : use = Use.original ∨ use = Use.replacement ∨ use = Use.none) (t : ℝ) (ht : t ∈ Icc (0 :
      ℝ) horizon) :
    2/5 < (ℛ).x t event-(ℛ).x t rival := by
  have hfocus := complete_native_focus s hs G hG use sourceQuery high ω hω hb hu
  have he := (complete_focus_prefix_activities s hs G hG use sourceQuery high ω hω hb hu ht
    (fun u hui j ↦ hfocus u ⟨hui.1,hui.2.trans ht.2⟩ j)).1
  have hr := rival_activity_small s hs G hG use sourceQuery high ω hω hb hu t ht
  have hn : 8*innovationAllowance < (1/100 : ℝ) := by norm_num [innovationAllowance,epsilon]
  linarith

end
end MindFormal.RetellingSeparation.Symmetric
