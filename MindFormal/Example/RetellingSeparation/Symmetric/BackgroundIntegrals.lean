import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.BackgroundTargets
import MindFormal.Run.RetellingSeparation.ActivityIntegral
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

theorem nonmotor_activity_integral
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) horizon)
    (hq : ∀ u ∈ Icc (0 : ℝ) t, ∀ i, (ℛ).pulse u i = if i = event then 1 else 0)
    (hW : ∀ u ∈ Icc (0 : ℝ) t, ∀ i, background i → (ℛ).W u i cue ≤ 1 / 500)
    (i : Contents) (hi : background i) (hm : ¬ratingMotor i) :
    (∫ u in (0 : ℝ)..t,(ℛ).x u i) ≤ 1000*epsilon+1000*innovationAllowance := by
  have hT := intervalIntegral.integral_mono_on (μ := volume) ht.1
    ((ℛ).target_integrable i ht.1) (calendarPulse_integrable 0 t) (by
      intro u hu
      exact nonmotor_target_calendar s hs G hG use sourceQuery high ω hω hb u
        ⟨hu.1,hu.2.trans ht.2⟩ (hq u hu) i hi hm (hW u hu i hi))
  have hx := activity_integral_bound (ℛ) i (a := 0) le_rfl ht.1 (by
    intro u hu
    exact hb u.toNNReal (Real.toNNReal_le_iff_le_coe.mpr (hu.2.trans ht.2)) _)
  rw [experiment_initial] at hx
  change (∫ u in (0 : ℝ)..t,(ℛ).x u i) ≤
    (initialActivity i+2*innovationAllowance)/((10^20 : ℚ) : ℝ)+
      (∫ u in (0 : ℝ)..t,(ℛ).target i u)+2*innovationAllowance*(t-0) at hx
  have hstart : (initialActivity i+2*innovationAllowance)/((10^20 : ℚ) : ℝ) ≤
      epsilon+innovationAllowance := by
    have hh := initialActivity_le i
    norm_num [epsilon,innovationAllowance] at *
    linarith
  have hbT := mul_le_mul_of_nonneg_left ht.2 (show 0 ≤ 2*innovationAllowance by
    positivity [allowance_pos])
  have hcal := calendarPulse_bill ht.1
  have hn : epsilon+innovationAllowance+600*epsilon+2*innovationAllowance*301 ≤
      1000*epsilon+1000*innovationAllowance := by
    norm_num [epsilon,innovationAllowance]
  change 2*innovationAllowance*t ≤ 2*innovationAllowance*301 at hbT
  linarith

/-- All background receiver clocks remain small even when the reporting
motors have their actual nonzero prompt responses. -/
theorem background_activity_integral
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) horizon)
    (hq : ∀ u ∈ Icc (0 : ℝ) t, ∀ i, (ℛ).pulse u i = if i = event then 1 else 0)
    (hW : ∀ u ∈ Icc (0 : ℝ) t, ∀ i, background i → (ℛ).W u i cue ≤ 1 / 500)
    (i : Contents) (hi : background i) :
    (∫ u in (0 : ℝ)..t,(ℛ).x u i) ≤ 1/10^12 := by
  by_cases hm : ratingMotor i
  · have hxC : Continuous (fun u ↦ (ℛ).x u cue) := by
      unfold PhysicalGlobalData.x mindActivity
      fun_prop
    have hxP : Continuous (fun u ↦ (ℛ).x u (motorPrompt i)) := by
      unfold PhysicalGlobalData.x mindActivity
      fun_prop
    have hF : IntervalIntegrable (fun u ↦ (1/500)*(ℛ).x u cue+
        3*(ℛ).x u (motorPrompt i)+10^5*epsilon) volume 0 t :=
      (((hxC.intervalIntegrable _ _).const_mul _).add
        ((hxP.intervalIntegrable _ _).const_mul _)).add intervalIntegrable_const
    have hT := intervalIntegral.integral_mono_on (μ := volume) ht.1
      ((ℛ).target_integrable i ht.1) hF (by
        intro u hu
        exact motor_target_envelope s hs G hG use sourceQuery high ω hω hb u
          ⟨hu.1,hu.2.trans ht.2⟩ (hq u hu) i hm (hW u hu i hi))
    rw [intervalIntegral.integral_add (((hxC.intervalIntegrable _ _).const_mul _).add
      ((hxP.intervalIntegrable _ _).const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_add ((hxC.intervalIntegrable _ _).const_mul _)
        ((hxP.intervalIntegrable _ _).const_mul _),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const,smul_eq_mul,sub_zero] at hT
    have hcue := nonmotor_activity_integral s hs G hG use sourceQuery high ω hω hb t ht hq hW cue
      (by norm_num [background,cue,event,original,replacement])
      (by norm_num [ratingMotor,cue,highOne,lowOne,highTwo,lowTwo])
    have hprompt := nonmotor_activity_integral s hs G hG use sourceQuery high ω hω hb t ht hq hW
      (motorPrompt i) (motorPrompt_zero_row i).1 (motorPrompt_zero_row i).2
    have hx := activity_integral_bound (ℛ) i (a := 0) le_rfl ht.1 (by
      intro u hu
      exact hb u.toNNReal (Real.toNNReal_le_iff_le_coe.mpr (hu.2.trans ht.2)) _)
    rw [experiment_initial] at hx
    have hi0 : initialActivity i = 0 := by
      rcases hm with rfl | rfl | rfl | rfl <;>
        norm_num [initialActivity, highOne, lowOne, highTwo, lowTwo, event, original, replacement,
          acknowledgement]
    change (∫ u in (0 : ℝ)..t,(ℛ).x u i) ≤
      (initialActivity i+2*innovationAllowance)/((10^20 : ℚ) : ℝ)+
        (∫ u in (0 : ℝ)..t,(ℛ).target i u)+2*innovationAllowance*(t-0) at hx
    rw [hi0] at hx
    have ht301 : t ≤ 301 := ht.2
    norm_num [epsilon,innovationAllowance] at *
    linarith
  · have hh := nonmotor_activity_integral s hs G hG use sourceQuery high ω hω hb t ht hq hW i hi hm
    have hn : 1000*epsilon+1000*innovationAllowance ≤ (1 : ℝ)/10^12 := by
      norm_num [epsilon,innovationAllowance]
    exact hh.trans hn

end
end MindFormal.RetellingSeparation.Symmetric
