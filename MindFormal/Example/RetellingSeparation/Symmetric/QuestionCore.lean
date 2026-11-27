import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.QuestionBackground
import MindFormal.Example.RetellingSeparation.Symmetric.QuestionWeights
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

theorem question_event_raw
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc delay 100)
    (hsmall : ∀ k, background k → k ≠ questionCue sourceQuery →
      (ℛ).x t k ≤ 16 * innovationAllowance) :
    |questionRaw s hs G hG use sourceQuery high ω t event-
      (421/20+(ℛ).W t event (questionCue sourceQuery)*(ℛ).x t (questionCue sourceQuery))| <
        errorBudget := by
  have htH : t ∈ Icc (0 : ℝ) horizon :=
    ⟨(by norm_num [delay,questionLength,epsilon] : (0 : ℝ)≤delay).trans ht.1,
      ht.2.trans (by norm_num [horizon])⟩
  have hp := abs_lt.mp (question_prediction_remainder s hs G hG use sourceQuery high ω hb t htH
    (questionCue sourceQuery) event (Or.inl rfl) hsmall)
  have hv := event_value_retention s hs G hG use sourceQuery high ω hω hb t htH
  have hs' := Saturation.magnitude_lipschitz.dist_le_mul ((ℛ).v t event 0 ()) 1
  norm_num [Real.dist_eq,Saturation.magnitude,Saturation.ratio] at hs'
  change |Saturation.magnitude ((ℛ).v t event 0 ())-1/2| ≤ |(ℛ).v t event 0 ()-1| at hs'
  have hm := abs_le.mp (hs'.trans hv)
  have hu : questionInput sourceQuery high t event=20 := by
    cases sourceQuery <;> norm_num [questionInput,questionCue,event,primary,cue,source]
  have he : |drive 20 1 (mindValue ((ℛ).state t) event)-441/20| ≤
      (21/10)*innovationAllowance := by
    norm_num only [drive]
    change |21*(1+Saturation.magnitude ((ℛ).v t event 0 ())/10)-441/20| ≤ _
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  unfold questionRaw
  rw [hu,ite_eq_left rfl]
  have hE : (21/10)*innovationAllowance+errorBudget/100 < errorBudget := by
    norm_num [innovationAllowance,errorBudget,epsilon]
  have he' := abs_le.mp he
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

theorem question_detail_raw
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc delay 100) (i : Contents) (hi : i = original ∨ i = replacement)
    (hsmall : ∀ k, background k → k ≠ questionCue sourceQuery →
      (ℛ).x t k ≤ 16 * innovationAllowance) :
    |questionRaw s hs G hG use sourceQuery high ω t i-
      (-1+(ℛ).W t i (questionCue sourceQuery)*(ℛ).x t (questionCue sourceQuery))| <
        errorBudget/100 := by
  have htH : t ∈ Icc (0 : ℝ) horizon :=
    ⟨(by norm_num [delay,questionLength,epsilon] : (0 : ℝ)≤delay).trans ht.1,
      ht.2.trans (by norm_num [horizon])⟩
  have hp := question_prediction_remainder s hs G hG use sourceQuery high ω hb t htH
    (questionCue sourceQuery) i (Or.inr hi) hsmall
  have hu : questionInput sourceQuery high t i=0 := by
    rcases hi with rfl | rfl <;> cases sourceQuery <;>
      norm_num [questionInput,questionCue,event,primary,cue,source,original,replacement]
  have hie : i≠event := by
    rcases hi with rfl | rfl <;> norm_num [original,replacement,event]
  unfold questionRaw
  rw [hu,ite_eq_right hie]
  simp only [drive,zero_add,zero_mul] 
  convert hp using 1 ; ring

theorem question_event_J_lower
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc delay 100)
    (hsmall : ∀ k, background k → k ≠ questionCue sourceQuery →
      (ℛ).x t k ≤ 16 * innovationAllowance) :
    21 ≤ questionJ s hs G hG use sourceQuery high ω t event := by
  have hr := abs_lt.mp (question_event_raw s hs G hG use sourceQuery high ω hω hb t ht hsmall)
  have htH : t ∈ Icc (0 : ℝ) horizon :=
    ⟨(by norm_num [delay,questionLength,epsilon] : (0 : ℝ)≤delay).trans ht.1,
      ht.2.trans (by norm_num [horizon])⟩
  have hx := activity_cap s hs G hG use sourceQuery high ω hb t htH (questionCue sourceQuery)
  have hw : -2*innovationAllowance ≤ (ℛ).W t event (questionCue sourceQuery) := by
    by_cases hq : sourceQuery=false
    · have hc : questionCue sourceQuery=cue := by rw [hq]; rfl
      rw [hc]
      have h := (question_event_cue_weight s hs G hG use sourceQuery high ω hω hb t ht).1
      linarith [allowance_pos]
    · have hc : questionCue sourceQuery=source := by
        have hqt : sourceQuery=true := by cases sourceQuery <;> simp_all
        rw [hqt]
        rfl
      rw [hc]
      exact inactive_lower s hs G hG use sourceQuery high ω hb t htH event source
        (by norm_num [preparedPresence,source,cue,original,replacement])
  have hp := mul_le_mul_of_nonneg_right hw hx.1
  have hb1 := mul_le_mul_of_nonneg_left hx.2.le allowance_pos.le
  have hnum : errorBudget+3*innovationAllowance < (1/20 : ℝ) := by
    norm_num [epsilon,innovationAllowance,errorBudget]
  apply le_trans (b:=questionRaw s hs G hG use sourceQuery high ω t event) _ (le_max_left _ _)
  nlinarith

end
end MindFormal.RetellingSeparation.Symmetric
