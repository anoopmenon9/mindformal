import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.BackgroundIntegrals
import MindFormal.Example.RetellingSeparation.Symmetric.CueIntegralUpper
import MindFormal.Example.RetellingSeparation.Symmetric.DelayBackgroundRelations
import MindFormal.Tools.RetellingSeparation.StrictEnclosure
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

/-- The background-row enclosure is derived on every native-focus prefix.
The prompt-duration envelope covers failures as well as successful returns;
no future action or reporting target is used to close this enclosure. -/
theorem background_cue_prefix
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    {H : ℝ} (hH : H ∈ Icc (0 : ℝ) horizon)
    (hq : ∀ u ∈ Icc (0 : ℝ) H, ∀ i, (ℛ).pulse u i = if i = event then 1 else 0) :
    ∀ t ∈ Icc (0 : ℝ) H, ∀ i, background i → (ℛ).W t i cue < 1/500 := by
  let I := {i : Contents // background i}
  have hh := strict_enclosure
    (fun (i : I) t ↦ (ℛ).W t i cue-1/500) (by
      intro i
      unfold PhysicalGlobalData.W mindRelation
      fun_prop) (by
      intro i
      rw [relation_initial,initial_background_cue i i.property]
      norm_num) (by
      intro t ht hpre i
      have htH : t ∈ Icc (0 : ℝ) horizon := ⟨ht.1,ht.2.trans hH.2⟩
      have hq' : ∀ u ∈ Icc (0 : ℝ) t, ∀ k,
          (ℛ).pulse u k = if k = event then 1 else 0 :=
        fun u hu k ↦ hq u ⟨hu.1,hu.2.trans ht.2⟩ k
      have hW : ∀ u ∈ Icc (0 : ℝ) t, ∀ k, background k → (ℛ).W u k cue ≤ 1/500 := by
        intro u hu k hk
        have hz := hpre u hu ⟨k,hk⟩
        change (ℛ).W u k cue-1/500 ≤ 0 at hz
        linarith
      have hX := background_activity_integral s hs G hG use sourceQuery high ω hω hb t htH
        hq' hW i i.property
      let E0 := fun u ↦ (1/180000 : ℝ)+11*calendarPulse u
      have hEi : IntervalIntegrable E0 volume 0 t :=
        intervalIntegrable_const.add ((calendarPulse_integrable 0 t).const_mul 11)
      have hbill := cue_upper_integral_bill s hs G hG use sourceQuery high ω hb E0 htH i hEi
        (fun u _ ↦ add_nonneg (by norm_num) (mul_nonneg (by norm_num) (calendarPulse_nonnegative
          u)))
        (fun u hu ↦ background_drive_calendar s hs G hG use sourceQuery high ω hω u
          ⟨hu.1,hu.2.trans htH.2⟩ (hq' u hu) i i.property) hX
      rw [initial_background_cue i i.property] at hbill
      dsimp only [E0] at hbill
      rw [intervalIntegral.integral_add intervalIntegrable_const
        ((calendarPulse_integrable 0 t).const_mul 11),
        intervalIntegral.integral_const_mul,intervalIntegral.integral_const,
        smul_eq_mul,sub_zero] at hbill
      have hcal := calendarPulse_bill ht.1
      have hcoef : 0 ≤ (1/180000 : ℝ)+20*epsilon+100*innovationAllowance := by
        positivity [epsilon_pos,allowance_pos]
      have htime := mul_le_mul_of_nonneg_left htH.2 hcoef
      change ((1/180000 : ℝ)+20*epsilon+100*innovationAllowance)*t ≤
        ((1/180000 : ℝ)+20*epsilon+100*innovationAllowance)*301 at htime
      have hn : ((1/180000 : ℝ)+20*epsilon+100*innovationAllowance)*301+
          6600*epsilon+1/10^12+2*innovationAllowance < 1/500 := by
        norm_num [epsilon,innovationAllowance]
      change (ℛ).W t i cue-1/500 < 0
      nlinarith)
  intro t ht i hi
  have hz := hh t ht ⟨i,hi⟩
  change (ℛ).W t i cue-1/500 < 0 at hz
  linarith

theorem background_integral_prefix
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    {H : ℝ} (hH : H ∈ Icc (0 : ℝ) horizon)
    (hq : ∀ u ∈ Icc (0 : ℝ) H, ∀ i, (ℛ).pulse u i = if i = event then 1 else 0)
    (i : Contents) (hi : background i) :
    (∫ u in (0 : ℝ)..H,(ℛ).x u i) ≤ 1/10^12 :=
  background_activity_integral s hs G hG use sourceQuery high ω hω hb H hH hq
    (fun u hu k hk ↦ (background_cue_prefix s hs G hG use sourceQuery high ω hω hb hH hq u hu k
      hk).le)
    i hi

end
end MindFormal.RetellingSeparation.Symmetric
