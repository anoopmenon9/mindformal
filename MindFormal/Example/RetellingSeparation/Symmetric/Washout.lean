import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.FocusContinuation
import MindFormal.Example.RetellingSeparation.Symmetric.TriggerWindows
import MindFormal.Tools.RetellingSeparation.Settling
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

set_option maxHeartbeats 400000 in
-- Exact rational estimates and finite content cases need this elaboration budget.
theorem global_trigger_zero_target
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (hu : use = Use.original ∨ use = Use.replacement ∨ use = Use.none) (t : ℝ) (ht : t ∈ Icc (0 :
      ℝ) horizon)
    (i : Contents) (hi : trigger i) (hw : t < triggerStart i ∨ triggerStop i ≤ t) :
    (ℛ).target i t = 0 := by
  have hfocus := complete_native_focus s hs G hG use sourceQuery high ω hω hb hu
  have hW := background_cue_prefix s hs G hG use sourceQuery high ω hω hb
    (show (horizon : ℝ) ∈ Icc (0 : ℝ) horizon by norm_num [horizon]) hfocus
  have hibg := trigger_background hi
  exact nonmotor_zero_target s hs G hG use sourceQuery high ω hb ht (hfocus t ht) i hibg.1 hibg.2.1
    (actual_trigger_off_input s hs G hG use sourceQuery high ω hω t ht.1 i hi hw)
    (hW t ht i hibg.1).le

set_option maxHeartbeats 400000 in
-- Exact rational estimates and finite content cases need this elaboration budget.
set_option exponentiation.threshold 1000 in
/-- A deliberately loose one-unit finite washout follows from the actual
original-driver restart; no activity is reset and no new noise is supplied. -/
theorem unit_washout
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    {a t : ℝ} (ha : 0 ≤ a) (ht : t ≤ horizon) (hgap : a + 1 ≤ t)
    (i : Contents) (hT : ∀ u ∈ Ioc a t, (ℛ).target i u = 0) : (ℛ).x t i ≤ 5*innovationAllowance :=
      by
  have hat : a ≤ t := by linarith
  have hh := zero_target_restart_tight (ℛ) i ha hat allowance_pos.le hT
    (fun u hui ↦ hb u.toNNReal (Real.toNNReal_le_iff_le_coe.mpr (hui.2.trans ht)) _)
  change (ℛ).x t i ≤ (ℛ).x a i*Real.exp (-(ℛ).data.activity.ν*(t-a))+4*innovationAllowance at hh
  have hx := (activity_cap s hs G hG use sourceQuery high ω hb a ⟨ha,hat.trans ht⟩ i).2.le
  have hν : (ℛ).data.activity.ν = (10^20 : ℝ) := by change ((10^20 : ℚ) : ℝ) = _; norm_num
  have he := exp_neg_three_hundred (show 300 ≤ (ℛ).data.activity.ν*(t-a) by rw [hν]; nlinarith)
  rw [← neg_mul] at he
  have hp := mul_le_mul hx he (Real.exp_pos _).le (by norm_num : (0 : ℝ) ≤ 101/100)
  have hn : (101/100 : ℝ)*(1/2)^300+4*innovationAllowance < 5*innovationAllowance := by
    rw [show (300 : ℕ) = 30*10 from rfl,pow_mul]
    norm_num [innovationAllowance,epsilon]
  exact hh.trans (by linarith)

set_option maxHeartbeats 400000 in
-- Exact rational estimates and finite content cases need this elaboration budget.
theorem trigger_activity_before
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (hu : use = Use.original ∨ use = Use.replacement ∨ use = Use.none) (t : ℝ) (ht : t ∈ Icc (0 :
      ℝ) horizon)
    (i : Contents) (hi : trigger i) (ha : t < triggerStart i) : (ℛ).x t i ≤ 4*innovationAllowance
      := by
  have hh := zero_target_restart_tight (ℛ) i (a := 0) le_rfl ht.1 allowance_pos.le
    (fun u hui ↦ global_trigger_zero_target s hs G hG use sourceQuery high ω hω hb hu u
      ⟨hui.1.le,hui.2.trans ht.2⟩ i hi (Or.inl (hui.2.trans_lt ha)))
    (fun u hui ↦ hb u.toNNReal (Real.toNNReal_le_iff_le_coe.mpr (hui.2.trans ht.2)) _)
  rw [experiment_initial] at hh
  have hi0 : mindActivity preparation.val i = 0 := by
    rcases hi with rfl | rfl | rfl | rfl <;>
      norm_num [preparation, preparedState, mindActivity, initialActivity, cue, source, promptOne,
        promptTwo,
        event,original,replacement,acknowledgement]
  change (ℛ).x t i ≤ mindActivity preparation.val i*Real.exp _+4*innovationAllowance at hh
  simpa only [hi0,zero_mul,zero_add] using hh

set_option maxHeartbeats 400000 in
-- Exact rational estimates and finite content cases need this elaboration budget.
theorem trigger_activity_after
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (hu : use = Use.original ∨ use = Use.replacement ∨ use = Use.none) (t : ℝ) (ht : t ≤ horizon)
    (i : Contents) (hi : trigger i) (ha : triggerStop i + 1 ≤ t) : (ℛ).x t i ≤
      5*innovationAllowance := by
  have hstop0 : 0 ≤ triggerStop i := by
    rcases hi with rfl | rfl | rfl | rfl <;>
      norm_num [triggerStop,cue,source,promptOne,promptTwo,questionLength,epsilon]
  exact unit_washout s hs G hG use sourceQuery high ω hb hstop0 ht ha i
    (fun u hui ↦ global_trigger_zero_target s hs G hG use sourceQuery high ω hω hb hu u
      ⟨hstop0.trans hui.1.le,hui.2.trans ht⟩ i hi (Or.inr hui.1.le))

set_option maxHeartbeats 400000 in
-- Exact rational estimates and finite content cases need this elaboration budget.
theorem old_cues_after_washout
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (hu : use = Use.original ∨ use = Use.replacement ∨ use = Use.none) (t : ℝ) (ht : t ∈ Icc (102
      : ℝ) horizon) :
    (ℛ).x t cue ≤ 5*innovationAllowance ∧ (ℛ).x t source ≤ 5*innovationAllowance := by
  have hq : questionLength < 1 := by norm_num [questionLength,epsilon]
  constructor
  · apply trigger_activity_after s hs G hG use sourceQuery high ω hω hb hu t ht.2 cue (Or.inl rfl)
    norm_num [triggerStop,cue,source]
    linarith [ht.1]
  · apply trigger_activity_after s hs G hG use sourceQuery high ω hω hb hu t ht.2 source (Or.inr
      (Or.inl rfl))
    norm_num [triggerStop,cue,source]
    linarith [ht.1]

set_option maxHeartbeats 400000 in
-- Exact rational estimates and finite content cases need this elaboration budget.
theorem detail_zero_after_washout
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (hu : use = Use.original ∨ use = Use.replacement ∨ use = Use.none) (t : ℝ) (ht : t ∈ Icc (102
      : ℝ) horizon)
    (i : Contents) (hi : i = original ∨ i = replacement) : (ℛ).target i t = 0 := by
  have hfocus := complete_native_focus s hs G hG use sourceQuery high ω hω hb hu
  have hD : delay ≤ t := by
    have hd : delay < (100 : ℝ) := by norm_num [delay,questionLength,epsilon]
    linarith [ht.1]
  have hr := postdelay_detail_raw_upper s hs G hG use sourceQuery high ω hω hb ⟨hD,ht.2⟩
    (fun u hui j ↦ hfocus u ⟨hui.1,hui.2.trans ht.2⟩ j) i hi
  have hc := old_cues_after_washout s hs G hG use sourceQuery high ω hω hb hu t ht
  have hx : 0 ≤ (ℛ).x t cue := ((ℛ).realPath t).property.1 cue
  have hw := (all_relations_bound s hs G hG use sourceQuery high ω hb t
    ⟨by linarith [ht.1],ht.2⟩ i cue).le
  have hp := mul_le_mul ((le_abs_self _).trans hw) hc.1 hx (by norm_num : (0 : ℝ) ≤ 20000)
  have hn : -1+20000*(5*innovationAllowance)+8*(5*innovationAllowance)+10^5*epsilon < (0 : ℝ) := by
    norm_num [epsilon,innovationAllowance]
  exact zero_target_of_raw_nonpos s hs G hG use sourceQuery high ω t i (by linarith [hc.2])

set_option maxHeartbeats 400000 in
-- Exact rational estimates and finite content cases need this elaboration budget.
theorem details_after_washout
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (hu : use = Use.original ∨ use = Use.replacement ∨ use = Use.none) (t : ℝ) (ht : t ∈ Icc (103
      : ℝ) horizon)
    (i : Contents) (hi : i = original ∨ i = replacement) : (ℛ).x t i ≤ 5*innovationAllowance := by
  exact unit_washout s hs G hG use sourceQuery high ω hb (a := 102) (by norm_num) ht.2 (by
    linarith [ht.1]) i
    (fun u hui ↦ detail_zero_after_washout s hs G hG use sourceQuery high ω hω hb hu u
      ⟨hui.1.le,hui.2.trans ht.2⟩ i hi)

end
end MindFormal.RetellingSeparation.Symmetric
