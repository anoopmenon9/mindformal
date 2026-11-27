import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.DelayNativeBounds
import MindFormal.Example.RetellingSeparation.Symmetric.CueUpper
import MindFormal.Tools.RetellingSeparation.DecayIntegral
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.RetellingSeparation.Symmetric
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

theorem initial_background_cue (i : Contents) (hi : background i) :
    initialRelation i cue=0 := by
  fin_cases i <;> norm_num [background,event,original,replacement] at hi <;>
    norm_num [initialRelation,event,cue,source,original,replacement,
      highOne,lowOne,highTwo,lowTwo,rival,promptOne,promptTwo]

variable {Ω : Type*} [MeasurableSpace Ω]
variable (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
  (hG : CompletedEquationGround G) (use : Use) (sourceQuery high : Bool) (ω : Ω)
local notation "ℰ" => experiment s hs G hG use sourceQuery high preparation
local notation "ℛ" => StateExperiment.supportHistory ℰ ω

theorem delay_background_integral
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) delay) (i : Contents) (hi : background i) :
    (∫ u in (0 : ℝ)..t,(ℛ).x u i) ≤ epsilon+8*innovationAllowance*t := by
  have hc : Continuous (fun u ↦ (ℛ).x u i) := by
    unfold PhysicalGlobalData.x mindActivity
    fun_prop
  have hx0 : 0 ≤ initialActivity i := by
    unfold initialActivity
    split_ifs <;> norm_num
  have hh := decay_integral_upper (ℛ).data.activity.ν_pos ht.1 hx0 _ hc (by
    intro u hu
    exact delay_background_bound s hs G hG use sourceQuery high ω hω hb u
      ⟨hu.1,hu.2.trans ht.2⟩ i hi)
  change (∫ u in (0 : ℝ)..t,(ℛ).x u i) ≤
    initialActivity i/((10^20 : ℚ) : ℝ)+8*innovationAllowance*t at hh
  have hnum : initialActivity i/((10^20 : ℚ) : ℝ) ≤ epsilon := by
    have h := initialActivity_le i
    norm_num [epsilon] at *
    linarith
  linarith

/-- All non-detail/non-event cue weights have a small positive part at
the end of the delay. Large negative values are not charged as support. -/
theorem delay_background_cue_upper
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) delay) (i : Contents) (hi : background i) :
    (ℛ).W t i cue ≤ 1/500 := by
  have hc : Continuous (fun u ↦ (ℛ).W u i cue) := by
    unfold PhysicalGlobalData.W mindRelation
    fun_prop
  have hD0 : 0 < delay := (by norm_num : (0 : ℝ)<99).trans delay_gt
  apply closed_prefix_le hc hD0 (fun r hr ↦ ?_) t ht
  have hrH : r ≤ (horizon : ℝ) := hr.2.le.trans
    (by norm_num [delay,questionLength,epsilon,horizon])
  have hh := cue_upper_bill s hs G hG use sourceQuery high ω hb
    ⟨hr.1,hrH⟩ i (E0:=1/100000) (X:=epsilon+8*innovationAllowance*r)
    (by norm_num) (by
      intro u hu
      have hui : u ∈ Ico (0 : ℝ) delay := ⟨hu.1,hu.2.trans_lt hr.2⟩
      rw [actual_delay_input s hs G hG use sourceQuery high ω hω u hui,
        delay_native_focus s hs G hG use sourceQuery high ω hω hb u
          ⟨hui.1,hui.2.le⟩ i]
      change drive (delayInput use high u i) (if i=event then 1 else 0)
        (mindValue ((ℛ).state u) i) ≤ _
      simp only [delayInput,hi.1,ite_false,zero_add,
        ordinaryInput_background use u i hi,add_zero]
      exact background_drive_bound s hs G hG use sourceQuery high ω u
        ⟨hu.1,hu.2.trans hrH⟩ i)
    (delay_background_integral s hs G hG use sourceQuery high ω hω hb r
      ⟨hr.1,hr.2.le⟩ i hi)
  rw [initial_background_cue i hi] at hh
  have hr100 : r ≤ (100 : ℝ) := hr.2.le.trans
    (by norm_num [delay,questionLength,epsilon])
  have hεr := mul_le_mul_of_nonneg_left hr100 epsilon_pos.le
  have hbr := mul_le_mul_of_nonneg_left hr100 allowance_pos.le
  have hnum : (1/100000 : ℝ)*100+2001*epsilon+10802*innovationAllowance < 1/500 := by
    norm_num [epsilon,innovationAllowance]
  nlinarith

end
end MindFormal.RetellingSeparation.Symmetric
