import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.BackgroundRows
import MindFormal.Example.RetellingSeparation.Symmetric.CalendarInput
import MindFormal.Example.RetellingSeparation.Symmetric.DelayTargets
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

theorem actual_target_le_raw_upper (t : ℝ) (i : Contents) {A : ℝ}
    (hA : 0 ≤ A) (hr : actualRaw s hs G hG use sourceQuery high ω t i ≤ A) :
    (ℛ).target i t ≤ A := by
  let J := fun k ↦ max (actualRaw s hs G hG use sourceQuery high ω t k) 0
  have hJ : J i ≤ A := max_le hr hA
  have h0 : ∀ k, 0 ≤ J k := fun _ ↦ le_max_right _ _
  have hp : 1 ≤ pool 1 J := by
    unfold pool
    linarith [Finset.sum_nonneg (fun k (_ : k ∈ Finset.univ) ↦ h0 k)]
  have hdiv : J i/pool 1 J ≤ J i := by
    apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hp)).mpr
    nlinarith [h0 i]
  rw [target_read]
  change max (J i/pool 1 J-1/1000) 0 ≤ A
  exact max_le (by linarith) hA

theorem nonmotor_target_calendar
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) horizon)
    (hq : ∀ i, (ℛ).pulse t i = if i = event then 1 else 0)
    (i : Contents) (hi : background i) (hm : ¬ratingMotor i)
    (hw : (ℛ).W t i cue ≤ 1 / 500) : (ℛ).target i t ≤ calendarPulse t := by
  rcases calendarPulse_zero_or_one t with hc | hc
  · have hp := background_prediction_envelope s hs G hG use sourceQuery high ω hb t ht i hw
    rw [initial_inactive_nonmotor ((ℛ).x t) i hi hm,add_zero] at hp
    have hd := background_drive_calendar s hs G hG use sourceQuery high ω hω t ht hq i hi
    rw [hc,mul_zero,add_zero] at hd
    change drive ((ℛ).input t i) ((ℛ).pulse t i) (mindValue ((ℛ).state t) i) ≤ _ at hd
    have hx := (activity_cap s hs G hG use sourceQuery high ω hb t ht cue).2
    have hr : actualRaw s hs G hG use sourceQuery high ω t i ≤ 0 := by
      unfold actualRaw
      have hn : (1/180000 : ℝ)-1+(1/500)*(101/100)+10^5*epsilon < 0 := by
        norm_num [epsilon]
      linarith
    rw [zero_target_of_raw_nonpos s hs G hG use sourceQuery high ω t i hr,hc]
  · have hx := (ℛ).target_bounds i t
    have hg := (ℛ).data.activity.g_pos
    linarith

theorem motor_input_zero
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (t : ℝ) (ht : 0 ≤ t) (i : Contents) (hi : ratingMotor i) : (ℛ).input t i = 0 := by
  rw [actual_inputRead s hs G hG use sourceQuery high ω hω t ht]
  apply inputRead_supported
  rcases hi with rfl | rfl | rfl | rfl <;>
    norm_num [mind,RationalMind.toInstance,data,highOne,lowOne,highTwo,lowTwo]

theorem motor_target_envelope
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) horizon)
    (hq : ∀ i, (ℛ).pulse t i = if i = event then 1 else 0)
    (i : Contents) (hi : ratingMotor i) (hw : (ℛ).W t i cue ≤ 1 / 500) :
    (ℛ).target i t ≤ (1/500)*(ℛ).x t cue+3*(ℛ).x t (motorPrompt i)+10^5*epsilon := by
  have hp := background_prediction_envelope s hs G hG use sourceQuery high ω hb t ht i hw
  rw [initial_inactive_motor ((ℛ).x t) i hi] at hp
  have hbase := activity_sharp_cap s hs G hG use sourceQuery high ω hb t ht (motorBase i)
  have hu := motor_input_zero s hs G hG use sourceQuery high ω hω t ht.1 i hi
  have hiE := (ratingMotor_background hi).1
  have hD : drive ((ℛ).input t i) ((ℛ).pulse t i) (mindValue ((ℛ).state t) i) = 0 := by
    rw [hu,hq i,ite_eq_right hiE]
    simp [drive]
  apply actual_target_le_raw_upper s hs G hG use sourceQuery high ω t i
  · exact add_nonneg (add_nonneg
      (mul_nonneg (by norm_num) (((ℛ).realPath t).property.1 cue))
      (mul_nonneg (by norm_num) (((ℛ).realPath t).property.1 (motorPrompt i))))
      (by positivity [epsilon_pos])
  · unfold actualRaw
    rw [hD]
    have hn : 2*innovationAllowance < (1/1000 : ℝ) := by
      norm_num [innovationAllowance,epsilon]
    linarith

end
end MindFormal.RetellingSeparation.Symmetric
