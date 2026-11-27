import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.DelayWriting
import MindFormal.Tools.RetellingSeparation.NoisyComparison
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.RetellingSeparation.Symmetric
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

theorem exp_neg_seven_le : Real.exp (-7) ≤ (1/128 : ℝ) := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h7 : (128 : ℝ) ≤ Real.exp 7 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ)≤2) h1 7
    norm_num only [← Real.exp_nat_mul,Nat.cast_ofNat,mul_one] at h
    exact h
  rw [Real.exp_neg]
  simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) h7

variable {Ω : Type*} [MeasurableSpace Ω]
variable (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
  (hG : CompletedEquationGround G) (use : Use) (sourceQuery high : Bool) (ω : Ω)
local notation "ℰ" => experiment s hs G hG use sourceQuery high preparation
local notation "ℛ" => StateExperiment.supportHistory ℰ ω
local notation "F" => cueForcing s hs G hG use sourceQuery high ω
local notation "L" => cueLoss s hs G hG use sourceQuery high ω

theorem delay_used_cue_strict
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Ico (0 : ℝ) delay) (i : Contents)
    (hi : (use = Use.original ∧ i = original) ∨ (use = Use.replacement ∧ i = replacement)) :
    relaxation (2/25) 28 5 t-2*innovationAllowance ≤ (ℛ).W t i cue ∧
      (ℛ).W t i cue ≤ 75/2+2*innovationAllowance := by
  let D := fun u ↦ assembledDrift (ℛ).data ((ℛ).input u) ((ℛ).pulse u) ((ℛ).state u) (.inl (i,cue))
  let ξ : ℝ → ℝ := fun u ↦ (ℛ).driver u.toNNReal (.inl (i,cue))
  have htH : t ≤ (horizon : ℝ) := ht.2.le.trans
    (by norm_num [delay,questionLength,epsilon,horizon])
  have hξ : ∀ u ∈ Icc (0 : ℝ) t, |ξ u| ≤ innovationAllowance := fun u hu ↦
    hb u.toNNReal (Real.toNNReal_le_iff_le_coe.mpr (hu.2.trans htH)) _
  have hinc : ∀ u ∈ Icc (0 : ℝ) t,
      (ℛ).W t i cue-(ℛ).W u i cue=(∫ v in u..t,D v)+(ξ t-ξ u) := fun u hu ↦
    physicalGlobal_increment (ℛ) (.inl (i,cue)) rfl hu.1 hu.2
  have hwc : Continuous (fun u ↦ (ℛ).W u i cue) := by
    unfold PhysicalGlobalData.W mindRelation
    fun_prop
  have hDi : IntervalIntegrable D volume 0 t :=
    physicalGlobal_drift_coordinate_integrable (ℛ) _ le_rfl ht.1
  have hparts (u : ℝ) (hu : u ∈ Icc (0 : ℝ) t) :=
    delay_used_parts s hs G hG use sourceQuery high ω hω hb u ⟨hu.1,hu.2.trans_lt ht.2⟩ i hi
  constructor
  · apply noisy_comparison_lower ht.1 (fun u ↦ (ℛ).W u i cue) D ξ
      (relaxation (2/25) 28 5) (fun u ↦ (2/25)*(28-relaxation (2/25) 28 5 u))
      hwc.continuousOn hDi (relaxation_deriv _ _ _)
      ((by unfold relaxation; fun_prop : Continuous (fun u : ℝ ↦
        (2/25)*(28-relaxation (2/25) 28 5 u))).intervalIntegrable _ _) hξ hinc
    · rw [relation_initial]
      have hI : (5 : ℝ) ≤ initialRelation i cue := by
        rcases hi with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;>
          norm_num [initialRelation,original,replacement,cue]
      simpa [relaxation] using hI
    · intro u hu hwu
      have hp := hparts u hu
      have hv := relaxation_bounds (rate:=2/25) (level:=28) (start:=5) (by norm_num)
        hu.1 (by norm_num) (by norm_num)
      have hl0 := cueLoss_nonnegative s hs G hG use sourceQuery high ω i u
      have hlw := mul_le_mul_of_nonneg_left hwu hl0
      have hlv := mul_le_mul_of_nonneg_right hp.2.2.2 hv.1
      let A := F i u-L i u*(ℛ).W u i cue
      have hA : (2/25)*(28-relaxation (2/25) 28 5 u) ≤ A := by
        dsimp only [A]
        nlinarith
      have hA0 : 0 ≤ A := le_trans (mul_nonneg (by norm_num) (sub_nonneg.mpr hv.2)) hA
      have hm := actual_gain_bounds s hs G hG use sourceQuery high ω u
      have hgain := mul_le_mul_of_nonneg_right hm.1 hA0
      dsimp only [D]
      rw [cue_parts s hs G hG use sourceQuery high ω hb u ⟨hu.1,hu.2.trans htH⟩ i]
      change (2/25)*(28-relaxation (2/25) 28 5 u) ≤ actualGain (ℛ) u*A
      linarith
  · apply noisy_comparison_upper ht.1 (fun u ↦ (ℛ).W u i cue) D ξ
      (fun _ ↦ 75/2) (fun _ ↦ 0) hwc.continuousOn hDi
      (fun u ↦ hasDerivAt_const u _) intervalIntegrable_const hξ hinc
    · rw [relation_initial]
      unfold initialRelation
      split_ifs <;> norm_num
    · intro u hu hwu
      have hp := hparts u hu
      have hl0 := cueLoss_nonnegative s hs G hG use sourceQuery high ω i u
      have hlw := mul_le_mul_of_nonneg_left hwu hl0
      have hA : F i u-L i u*(ℛ).W u i cue ≤ 0 := by nlinarith
      have hm := actual_gain_bounds s hs G hG use sourceQuery high ω u
      dsimp only [D]
      rw [cue_parts s hs G hG use sourceQuery high ω hb u ⟨hu.1,hu.2.trans htH⟩ i]
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hm.1]) hA

theorem delay_used_cue
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (i : Contents)
    (hi : (use = Use.original ∧ i = original) ∨ (use = Use.replacement ∧ i = replacement)) :
    27 < (ℛ).W delay i cue ∧ (ℛ).W delay i cue < 38 := by
  have hD0 : 0 < delay := (by norm_num : (0 : ℝ)<99).trans delay_gt
  have hlowc : Continuous (fun u ↦ relaxation (2/25) 28 5 u-(ℛ).W u i cue) := by
    unfold relaxation PhysicalGlobalData.W mindRelation
    fun_prop
  have huppc : Continuous (fun u ↦ (ℛ).W u i cue) := by
    unfold PhysicalGlobalData.W mindRelation
    fun_prop
  have hl := closed_prefix_le hlowc hD0 (b:=2*innovationAllowance) (by
    intro u hu
    have h := (delay_used_cue_strict s hs G hG use sourceQuery high ω hω hb u hu i hi).1
    linarith) delay ⟨hD0.le,le_rfl⟩
  have hu := closed_prefix_le huppc hD0 (b:=75/2+2*innovationAllowance)
    (fun u hu ↦ (delay_used_cue_strict s hs G hG use sourceQuery high ω hω hb u hu i hi).2)
    delay ⟨hD0.le,le_rfl⟩
  have hExp : Real.exp (-(2/25)*delay) ≤ (1/128 : ℝ) :=
    (Real.exp_le_exp.mpr (by linarith [delay_gt])).trans exp_neg_seven_le
  have hbnum : innovationAllowance < (1/1000 : ℝ) := by norm_num [innovationAllowance,epsilon]
  dsimp only [relaxation] at hl
  constructor <;> linarith

end
end MindFormal.RetellingSeparation.Symmetric
