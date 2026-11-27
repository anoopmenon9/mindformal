import MindFormal.Example.RetellingSeparation.DelayClocks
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
local notation "A" => receiverClock s hs G hG use sourceQuery high ω

theorem delay_unused_inactive_change
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) delay) (i k : Contents)
    (hi : i = original ∨ i = replacement) (hk : preparedPresence k = 0)
    (hu : ∀ u ∈ Ico (0 : ℝ) delay, ordinaryInput use u i = 0) :
    |(ℛ).W t i k-initialRelation i k| ≤ 2*epsilon+7000*innovationAllowance := by
  have htH : t ∈ Icc (0 : ℝ) horizon :=
    ⟨ht.1,ht.2.trans (by norm_num [delay,questionLength,epsilon,horizon])⟩
  have hA := delay_unused_clock s hs G hG use sourceQuery high ω hω hb t ht i hi hu
  have hA0 := receiverClock_nonnegative s hs G hG use sourceQuery high ω i ht.1
  have hE0 := (Real.exp_pos (-A i t)).le
  have hE1 : Real.exp (-A i t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hEl := Real.add_one_le_exp (-A i t)
  have hI0 := initialRelation_nonnegative i k
  have hI8 : initialRelation i k ≤ 8 := by
    unfold initialRelation
    split_ifs <;> norm_num
  have hd : |Real.exp (-A i t)*initialRelation i k-initialRelation i k| ≤ 8*A i t := by
    have hmul := mul_le_mul_of_nonneg_right hE1 hI0
    rw [one_mul] at hmul
    rw [abs_of_nonpos (sub_nonpos.mpr hmul)]
    have hgap : 0 ≤ 1-Real.exp (-A i t) := by linarith
    have hprod := mul_le_mul hI8 (show 1-Real.exp (-A i t) ≤ A i t by linarith)
      hgap (by norm_num : (0 : ℝ)≤8)
    nlinarith
  have hh := inactive_retention s hs G hG use sourceQuery high ω hb t htH i k hk
  have htri := abs_add_le ((ℛ).W t i k-Real.exp (-A i t)*initialRelation i k)
    (Real.exp (-A i t)*initialRelation i k-initialRelation i k)
  have ht100 : t < (100 : ℝ) := ht.2.trans_lt
    (by norm_num [delay,questionLength,epsilon])
  have hbt := mul_le_mul_of_nonneg_left ht100.le allowance_pos.le
  have heps := epsilon_pos
  have hb0 := allowance_pos
  ring_nf at htri
  linarith

theorem delay_source_retained
    (hω : (experiment s hs G hG .none sourceQuery high
      preparation).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c,
      |((experiment s hs G hG .none sourceQuery high preparation).supportHistory ω).driver t c| ≤
        innovationAllowance) :
    let R := (experiment s hs G hG .none sourceQuery high preparation).supportHistory ω
    |(R.W delay original source-R.W delay original otherSource)-8| < errorBudget := by
  dsimp only
  have hD0 : 0 ≤ delay := (by norm_num : (0 : ℝ)≤99).trans delay_gt.le
  have hj := delay_unused_inactive_change s hs G hG .none sourceQuery high ω hω hb
    delay ⟨hD0,le_rfl⟩ original source (Or.inl rfl)
    (by norm_num [preparedPresence,source,cue,original,replacement]) (by simp [ordinaryInput])
  have hl := delay_unused_inactive_change s hs G hG .none sourceQuery high ω hω hb
    delay ⟨hD0,le_rfl⟩ original otherSource (Or.inl rfl)
    (by norm_num [preparedPresence,otherSource,cue,original,replacement]) (by simp [ordinaryInput])
  have hj0 : initialRelation original source=8 := by norm_num [initialRelation,original,source,cue]
  have hl0 : initialRelation original otherSource=0 := by
    norm_num [initialRelation,original,otherSource,source,cue,replacement,highOne,highTwo,
      lowOne,lowTwo,promptOne,promptTwo,event,rival]
  rw [hj0] at hj
  rw [hl0,sub_zero] at hl
  have hnum : 2*(2*epsilon+7000*innovationAllowance) < errorBudget := by
    norm_num [epsilon,innovationAllowance,errorBudget]
  have hh := abs_sub
    (((experiment s hs G hG .none sourceQuery high preparation).supportHistory ω).W delay original
      source-8)
    (((experiment s hs G hG .none sourceQuery high preparation).supportHistory ω).W delay original
      otherSource)
  have hsum : (2*epsilon+7000*innovationAllowance)+
      (2*epsilon+7000*innovationAllowance) < errorBudget := by linarith
  convert ((hh.trans (add_le_add hj hl)).trans_lt hsum) using 1 ; congr 1 ; ring

end
end MindFormal.RetellingSeparation
