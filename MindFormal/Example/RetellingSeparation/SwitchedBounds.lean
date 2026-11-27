import MindFormal.Example.RetellingSeparation.DelayUsed
import MindFormal.Example.RetellingSeparation.DelayUnused
import MindFormal.Tools.RetellingSeparation.Settling
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.RetellingSeparation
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

theorem delay_detail_envelope
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) delay) (i : Contents)
    (hi : i = original ∨ i = replacement) :
    -delayNuisance/2 ≤ F i t ∧ F i t ≤ 1293/500 ∧
      F i t-L i t ≥ -delayNuisance ∧ L i t ≤ 43/500 := by
  have hx := delay_detail_activity_upper s hs G hG use sourceQuery high ω hω hb ht.1 ht.2
    (fun u hu j ↦ delay_native_focus s hs G hG use sourceQuery high ω hω hb u ⟨hu.1,hu.2.trans
      ht.2.le⟩ j)
    t ⟨ht.1,le_rfl⟩ i hi
  have htH : t ∈ Icc (0:ℝ) horizon := ⟨ht.1,ht.2.le.trans (by norm_num
    [delay,questionLength,epsilon,horizon])⟩
  have hxall := activity_cap s hs G hG use sourceQuery high ω hb t htH
  have hQ := abs_le.mp (delay_rowRemainder s hs G hG use sourceQuery high ω hω hb t ht i (Or.inr
    hi))
  have hcue : (ℛ).x t cue ≤ 8*innovationAllowance := by
    have hh := delay_background_bound s hs G hG use sourceQuery high ω hω hb t ⟨ht.1,ht.2.le⟩ cue
      (by norm_num [background,cue,event,original,replacement])
    simpa only [show initialActivity cue=0 by norm_num
      [initialActivity,cue,event,original,replacement,acknowledgement],
      zero_mul,zero_add] using hh
  have hd : 0 ≤ (ℛ).data.drive ((ℛ).input t i) ((ℛ).pulse t i) (mindValue ((ℛ).state t) i) ∧
      (ℛ).data.drive ((ℛ).input t i) ((ℛ).pulse t i) (mindValue ((ℛ).state t) i) ≤ 5001/1000 := by
    rcases ordinaryInput_values use t i with hu | hu
    · have hp : (ℛ).pulse t i=0 := by
        rw [delay_native_focus s hs G hG use sourceQuery high ω hω hb t ⟨ht.1,ht.2.le⟩ i]
        rcases hi with rfl | rfl <;> norm_num [original,replacement,event]
      rw [delay_detail_input s hs G hG use sourceQuery high ω hω ht.2 t ⟨ht.1,le_rfl⟩ i hi,hu,hp]
      change 0 ≤ drive 0 0 _ ∧ drive 0 0 _ ≤ 5001/1000
      norm_num [drive]
    · have hh := delay_detail_drive s hs G hG use sourceQuery high ω hω hb t ht i hi hu
      exact ⟨by linarith [hh.1],hh.2⟩
  have hn : 10*innovationAllowance+3*epsilon < delayNuisance/2 ∧
      delayNuisance+10*innovationAllowance+3*epsilon < (1/10000:ℝ) := by
    norm_num [delayNuisance,innovationAllowance,epsilon]
  have hε := epsilon_pos
  dsimp only [cueForcing,cueLoss]
  refine ⟨by linarith [(hxall i).1],by linarith [hd.2,hQ.1,hn.2,allowance_pos,epsilon_pos],?_,?_⟩
  · nlinarith [(hxall original).2,(hxall replacement).2]
  · nlinarith [(hxall original).2,(hxall replacement).2]

theorem delay_detail_cue_linear_upper
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) delay) (i : Contents)
    (hi : i = original ∨ i = replacement) :
    (ℛ).W t i cue ≤ initialRelation i cue+(26/5)*t+2*innovationAllowance := by
  let D := fun u ↦ assembledDrift (ℛ).data ((ℛ).input u) ((ℛ).pulse u) ((ℛ).state u) (.inl (i,cue))
  have htH : t ≤ horizon := ht.2.le.trans (by norm_num [delay,questionLength,epsilon,horizon])
  apply noisy_comparison_upper ht.1 (fun u ↦ (ℛ).W u i cue) D
    (fun u ↦ (ℛ).driver u.toNNReal (.inl (i,cue)))
    (fun u ↦ initialRelation i cue+(26/5)*u) (fun _ ↦ 26/5)
    (by unfold PhysicalGlobalData.W mindRelation; fun_prop)
    (physicalGlobal_drift_coordinate_integrable (ℛ) _ le_rfl ht.1)
    (fun u ↦ by simpa using ((hasDerivAt_id u).const_mul (26/5)).const_add (initialRelation i cue))
    intervalIntegrable_const
    (fun u hu ↦ hb u.toNNReal (Real.toNNReal_le_iff_le_coe.mpr (hu.2.trans htH)) _)
    (fun u hu ↦ physicalGlobal_increment (ℛ) (.inl (i,cue)) rfl hu.1 hu.2)
  · rw [relation_initial]
    simp
  · intro u hu hwu
    have hF := (delay_detail_envelope s hs G hG use sourceQuery high ω hω hb
      ⟨hu.1,hu.2.trans_lt ht.2⟩ i hi).2.1
    have hL := cueLoss_nonnegative s hs G hG use sourceQuery high ω i u
    have hI : 0 ≤ initialRelation i cue := by unfold initialRelation; split_ifs <;> norm_num
    have hw0 : 0 ≤ (ℛ).W u i cue := by linarith [hu.1]
    have hA : F i u-L i u*(ℛ).W u i cue ≤ 1293/500 := by nlinarith
    have hm := actual_gain_bounds s hs G hG use sourceQuery high ω u
    have hm0 : 0 ≤ actualGain (ℛ) u := by linarith
    have hmul := mul_le_mul_of_nonneg_left hA hm0
    dsimp only [D]
    rw [cue_parts s hs G hG use sourceQuery high ω hb u ⟨hu.1,hu.2.trans htH⟩ i]
    nlinarith

theorem delay_detail_cue_positive
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) delay) (i : Contents)
    (hi : i = original ∨ i = replacement) : 9/10 < (ℛ).W t i cue := by
  let D := fun u ↦ assembledDrift (ℛ).data ((ℛ).input u) ((ℛ).pulse u) ((ℛ).state u) (.inl (i,cue))
  have htH : t ≤ horizon := ht.2.le.trans (by norm_num [delay,questionLength,epsilon,horizon])
  have hh := noisy_comparison_lower ht.1 (fun u ↦ (ℛ).W u i cue) D
    (fun u ↦ (ℛ).driver u.toNNReal (.inl (i,cue)))
    (fun u ↦ 1-2*delayNuisance*u) (fun _ ↦ -2*delayNuisance)
    (by unfold PhysicalGlobalData.W mindRelation; fun_prop)
    (physicalGlobal_drift_coordinate_integrable (ℛ) _ le_rfl ht.1)
    (fun u ↦ by convert ((hasDerivAt_id u).const_mul (-2*delayNuisance)).const_add 1 using 1 <;>
      simp only [id_eq,mul_one] ; ring)
    intervalIntegrable_const
    (fun u hu ↦ hb u.toNNReal (Real.toNNReal_le_iff_le_coe.mpr (hu.2.trans htH)) _)
    (fun u hu ↦ physicalGlobal_increment (ℛ) (.inl (i,cue)) rfl hu.1 hu.2) (by
      rw [relation_initial]
      rcases hi with rfl | rfl <;> norm_num [initialRelation,original,replacement,cue]) (by
      intro u hu hwu
      have hF := (delay_detail_envelope s hs G hG use sourceQuery high ω hω hb
        ⟨hu.1,hu.2.trans_lt ht.2⟩ i hi).2.2.1
      have hL := cueLoss_nonnegative s hs G hG use sourceQuery high ω i u
      have hN : 0 ≤ delayNuisance := by unfold delayNuisance; positivity [epsilon_pos,allowance_pos]
      have hwu1 : (ℛ).W u i cue ≤ 1 := by nlinarith [mul_nonneg hN hu.1]
      have hA : -delayNuisance ≤ F i u-L i u*(ℛ).W u i cue := by nlinarith
      have hm := actual_gain_bounds s hs G hG use sourceQuery high ω u
      have hm0 : 0 ≤ actualGain (ℛ) u := by linarith
      have hmul := mul_le_mul_of_nonneg_left hA hm0
      dsimp only [D]
      rw [cue_parts s hs G hG use sourceQuery high ω hb u ⟨hu.1,hu.2.trans htH⟩ i]
      nlinarith)
  have ht100 : t < 100 := ht.2.trans (by norm_num [delay,questionLength,epsilon])
  have hnum : 200*delayNuisance+2*innovationAllowance < (1/10:ℝ) := by
    norm_num [delayNuisance,innovationAllowance,epsilon]
  have hN : 0 ≤ delayNuisance := by unfold delayNuisance; positivity [epsilon_pos,allowance_pos]
  nlinarith
end
end MindFormal.RetellingSeparation
