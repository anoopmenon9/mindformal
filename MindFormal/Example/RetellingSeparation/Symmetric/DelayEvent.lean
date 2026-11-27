import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.DelayEventWriting
import MindFormal.Example.RetellingSeparation.Symmetric.DelayUsed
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
local notation "F" => cueForcing s hs G hG use sourceQuery high ω
local notation "L" => cueLoss s hs G hG use sourceQuery high ω

theorem delay_event_cue_strict
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Ico (0 : ℝ) delay) :
    relaxation (253/500) 22 0 t-2*innovationAllowance ≤ (ℛ).W t event cue ∧
      (ℛ).W t event cue ≤ 63/2+2*innovationAllowance := by
  let D := fun u ↦ assembledDrift (ℛ).data ((ℛ).input u) ((ℛ).pulse u) ((ℛ).state u) (.inl
    (event,cue))
  let ξ : ℝ → ℝ := fun u ↦ (ℛ).driver u.toNNReal (.inl (event,cue))
  have htH : t ≤ (horizon : ℝ) := ht.2.le.trans
    (by norm_num [delay,questionLength,epsilon,horizon])
  have hξ : ∀ u ∈ Icc (0 : ℝ) t, |ξ u| ≤ innovationAllowance := fun u hu ↦
    hb u.toNNReal (Real.toNNReal_le_iff_le_coe.mpr (hu.2.trans htH)) _
  have hinc : ∀ u ∈ Icc (0 : ℝ) t,
      (ℛ).W t event cue-(ℛ).W u event cue=(∫ v in u..t,D v)+(ξ t-ξ u) := fun u hu ↦
    physicalGlobal_increment (ℛ) (.inl (event,cue)) rfl hu.1 hu.2
  have hwc : Continuous (fun u ↦ (ℛ).W u event cue) := by
    unfold PhysicalGlobalData.W mindRelation
    fun_prop
  have hDi : IntervalIntegrable D volume 0 t :=
    physicalGlobal_drift_coordinate_integrable (ℛ) _ le_rfl ht.1
  have heq (u : ℝ) (hu : u ∈ Icc (0 : ℝ) t) :
      D u=actualGain (ℛ) u*(F event u-L event u*(ℛ).W u event cue) :=
    cue_parts s hs G hG use sourceQuery high ω hb u ⟨hu.1,hu.2.trans htH⟩ event
  have hp (u : ℝ) (hu : u ∈ Icc (0 : ℝ) t) :=
    delay_event_parts s hs G hG use sourceQuery high ω hω hb u ⟨hu.1,hu.2.trans_lt ht.2⟩
  constructor
  · have hh := positive_gain_relaxation_lower ht.1 (b:=innovationAllowance)
      (rate:=253/500) (level:=22) (start:=0) (fun u ↦ (ℛ).W u event cue) D ξ
      (actualGain (ℛ)) (F event) (L event) hwc.continuousOn hDi hξ hinc
      (by norm_num) le_rfl (by norm_num) (by
        rw [relation_initial]
        exact initialRelation_nonnegative _ _) heq
      (fun u _ ↦ (actual_gain_bounds s hs G hG use sourceQuery high ω u).1)
      (fun u hu ↦ ⟨cueLoss_nonnegative s hs G hG use sourceQuery high ω event u,(hp u hu).2.2.2⟩)
      (fun u hu ↦ by linarith [(hp u hu).1])
    simpa only [sub_zero] using hh
  · apply positive_gain_ceiling ht.1 (b:=innovationAllowance) (level:=63/2)
      (fun u ↦ (ℛ).W u event cue) D ξ (actualGain (ℛ)) (F event) (L event)
      hwc.continuousOn hDi hξ hinc
    · rw [relation_initial]
      norm_num [initialRelation,event,original,replacement,cue,source,highOne,highTwo,
        lowOne,lowTwo]
    · exact heq
    · intro u _
      linarith [(actual_gain_bounds s hs G hG use sourceQuery high ω u).1]
    · exact fun u _ ↦ cueLoss_nonnegative s hs G hG use sourceQuery high ω event u
    · intro u hu
      linarith [(hp u hu).2.1,(hp u hu).2.2.1]

theorem delay_event_cue_bounds
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) delay) :
    relaxation (253/500) 22 0 t-2*innovationAllowance ≤ (ℛ).W t event cue ∧
      (ℛ).W t event cue < 32 := by
  have hD0 : 0 < delay := (by norm_num : (0 : ℝ)<99).trans delay_gt
  have hlowc : Continuous (fun u ↦ relaxation (253/500) 22 0 u-(ℛ).W u event cue) := by
    unfold relaxation PhysicalGlobalData.W mindRelation
    fun_prop
  have huppc : Continuous (fun u ↦ (ℛ).W u event cue) := by
    unfold PhysicalGlobalData.W mindRelation
    fun_prop
  have hl := closed_prefix_le hlowc hD0 (b:=2*innovationAllowance) (by
    intro u hu
    have h := (delay_event_cue_strict s hs G hG use sourceQuery high ω hω hb u hu).1
    linarith) t ht
  have hu := closed_prefix_le huppc hD0 (b:=63/2+2*innovationAllowance)
    (fun u hu ↦ (delay_event_cue_strict s hs G hG use sourceQuery high ω hω hb u hu).2) t ht
  have hbnum : innovationAllowance < (1/1000 : ℝ) := by norm_num [innovationAllowance,epsilon]
  constructor <;> linarith

theorem delay_event_cue_late
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc (98 : ℝ) delay) :
    21 < (ℛ).W t event cue ∧ (ℛ).W t event cue < 32 := by
  have hh := delay_event_cue_bounds s hs G hG use sourceQuery high ω hω hb t
    ⟨(by norm_num : (0 : ℝ)≤98).trans ht.1,ht.2⟩
  have he : Real.exp (-(253/500)*t) ≤ (1/128 : ℝ) :=
    (Real.exp_le_exp.mpr (by linarith [ht.1])).trans exp_neg_seven_le
  have hbnum : innovationAllowance < (1/1000 : ℝ) := by norm_num [innovationAllowance,epsilon]
  dsimp only [relaxation] at hh
  exact ⟨by linarith,hh.2⟩

end
end MindFormal.RetellingSeparation.Symmetric
