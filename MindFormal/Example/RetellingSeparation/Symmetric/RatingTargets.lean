import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.RatingPool
import MindFormal.Run.RetellingSeparation.EndpointLead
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
local notation "J" => transformed s hs G hG use sourceQuery high ω

theorem rating_target_floors
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (hu : use = Use.original ∨ use = Use.replacement ∨ use = Use.none)
    (second : Bool) {a : Contents}
    (he : (((ℛ).native horizon false).search (ratingIndex second - 1)).event =
      some (ratingTime second - 100, a))
    (t : ℝ) (ht : t ∈ Icc (ratingTime second - questionLength) (ratingTime second)) :
    32/125 ≤ (ℛ).target (ratingPrompt second) t ∧ 599/1000 ≤ (ℛ).target event t := by
  have hphase := rating_phase_bounds second ht
  have ht102 : t ∈ Icc (102 : ℝ) horizon := ⟨by linarith [hphase.1],hphase.2.1⟩
  have hpool := rating_pool_upper s hs G hG use sourceQuery high ω hω hb hu second he t ht
  have hpos := pool_pos 1 (J t) (by norm_num) (fun i ↦ le_max_right _ _)
  have hp := (rating_prompt_J s hs G hG use sourceQuery high ω hω hb hu second he t ht).1
  have hE := (rating_event_J s hs G hG use sourceQuery high ω hω hb hu t ht102).1
  have hbudget : errorBudget < (1/1000 : ℝ) := by norm_num [errorBudget,epsilon]
  have hpdiv : 257/1000 ≤ J t (ratingPrompt second)/pool 1 (J t) :=
    (le_div_iff₀ hpos).mpr (by linarith)
  have hediv : 3/5 ≤ J t event/pool 1 (J t) := (le_div_iff₀ hpos).mpr (by linarith)
  constructor
  · rw [target_read]
    exact (by linarith : 32/125 ≤ J t (ratingPrompt second)/pool 1 (J t)-1/1000).trans
      (le_max_left _ _)
  · rw [target_read]
    exact (by linarith : 599/1000 ≤ J t event/pool 1 (J t)-1/1000).trans (le_max_left _ _)

theorem rating_settled_floor
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (second : Bool) (i : Contents) {lo : ℝ} (hlo : lo ∈ Icc (0 : ℝ) 1)
    (hT : ∀ u ∈ Ico (ratingTime second - questionLength) (ratingTime second), lo ≤ (ℛ).target i u)
    (t : ℝ) (ht : t ∈ Icc (ratingTime second - questionLength + 10 * epsilon) (ratingTime second)) :
    lo-lo/1024-4*innovationAllowance ≤ (ℛ).x t i := by
  have hq : questionLength < 1 := by norm_num [questionLength,epsilon]
  have ha0 : 0 ≤ ratingTime second-questionLength := by cases second <;> norm_num [ratingTime] <;>
    linarith
  have hat : ratingTime second-questionLength < t := by linarith [ht.1,epsilon_pos]
  have htH : t ≤ horizon := by
    cases second <;> norm_num [ratingTime] at ht <;> norm_num [horizon] <;> linarith [ht.2]
  have hf := activity_floor_endpoint (ℛ) i ha0 hat hlo.1 hlo.2 allowance_pos.le
    (fun u hui ↦ hb u.toNNReal (Real.toNNReal_le_iff_le_coe.mpr (hui.2.trans htH)) _)
    (fun u hui ↦ hT u ⟨hui.1,hui.2.trans_le ht.2⟩)
  change lo-lo*Real.exp (-(ℛ).data.activity.ν*(t-(ratingTime second-questionLength)))-
    4*innovationAllowance ≤ (ℛ).x t i at hf
  have hex := exp_neg_ten (a := (ℛ).data.activity.ν*(t-(ratingTime second-questionLength))) (by
    change 10 ≤ ((10^20 : ℚ) : ℝ)*(t-(ratingTime second-questionLength))
    have htime := ht.1
    norm_num [epsilon] at htime ⊢
    linarith)
  norm_num at hex
  rw [← neg_mul] at hex
  have hm := mul_le_mul_of_nonneg_left hex hlo.1
  linarith

theorem rating_settled_states
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (hu : use = Use.original ∨ use = Use.replacement ∨ use = Use.none)
    (second : Bool) {a : Contents}
    (he : (((ℛ).native horizon false).search (ratingIndex second - 1)).event =
      some (ratingTime second - 100, a))
    (t : ℝ) (ht : t ∈ Icc (ratingTime second - questionLength + 10 * epsilon) (ratingTime second)) :
    1/4 < (ℛ).x t (ratingPrompt second) ∧ 59/100 < (ℛ).x t event := by
  have hp := rating_settled_floor s hs G hG use sourceQuery high ω hb second (ratingPrompt second)
    (lo := 32/125) (by constructor <;> norm_num)
    (fun u hui ↦ (rating_target_floors s hs G hG use sourceQuery high ω hω hb hu second he u
      ⟨hui.1,hui.2.le⟩).1) t ht
  have hevent := rating_settled_floor s hs G hG use sourceQuery high ω hb second event
    (lo := 599/1000) (by constructor <;> norm_num)
    (fun u hui ↦ (rating_target_floors s hs G hG use sourceQuery high ω hω hb hu second he u
      ⟨hui.1,hui.2.le⟩).2) t ht
  have hn : 4*innovationAllowance < (1/100000 : ℝ) := by norm_num [innovationAllowance,epsilon]
  exact ⟨by linarith,by linarith⟩

theorem rating_high_target_floor
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (hu : use = Use.original ∨ use = Use.replacement ∨ use = Use.none)
    (second : Bool) {a : Contents}
    (he : (((ℛ).native horizon false).search (ratingIndex second - 1)).event =
      some (ratingTime second - 100, a))
    (t : ℝ) (ht : t ∈ Icc (ratingTime second - questionLength + 10 * epsilon) (ratingTime second)) :
    1/125 ≤ (ℛ).target (ratingHigh second) t := by
  have ht' : t ∈ Icc (ratingTime second-questionLength) (ratingTime second) :=
    ⟨by linarith [ht.1,epsilon_pos],ht.2⟩
  have hphase := rating_phase_bounds second ht'
  have hm : ratingMotor (ratingHigh second) := by cases second <;> simp [ratingHigh,ratingMotor]
  have hp := rating_settled_states s hs G hG use sourceQuery high ω hω hb hu second he t ht
  have hr := (abs_lt.mp (rating_motor_raw s hs G hG use sourceQuery high ω hω hb hu t
    ⟨by linarith [hphase.1],hphase.2.1⟩ (ratingHigh second) hm)).1
  have hbase : motorBase (ratingHigh second) = event := by cases second <;> norm_num
    [ratingHigh,motorBase,highOne,highTwo]
  have hprompt : motorPrompt (ratingHigh second) = ratingPrompt second := by
    cases second <;> norm_num [ratingHigh,motorPrompt,ratingPrompt,highOne,highTwo,lowOne]
  rw [hbase,hprompt] at hr
  have hn : errorBudget/2 < (1/1000 : ℝ) := by norm_num [errorBudget,epsilon]
  have hJ : 337/1000 ≤ J t (ratingHigh second) :=
    (show 337/1000 ≤ actualRaw s hs G hG use sourceQuery high ω t (ratingHigh second) by
      linarith).trans
      (le_max_left _ _)
  have hpool := rating_pool_upper s hs G hG use sourceQuery high ω hω hb hu second he t ht'
  have hpos := pool_pos 1 (J t) (by norm_num) (fun i ↦ le_max_right _ _)
  have hdiv : 9/1000 ≤ J t (ratingHigh second)/pool 1 (J t) := (le_div_iff₀ hpos).mpr (by linarith)
  rw [target_read]
  exact (show 1/125 ≤ J t (ratingHigh second)/pool 1 (J t)-1/1000 by linarith).trans (le_max_left
    _ _)

end
end MindFormal.RetellingSeparation.Symmetric
