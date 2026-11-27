import MindFormal.Example.RetellingSeparation.DelayUsed
import MindFormal.Example.RetellingSeparation.DelayUnused
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.RetellingSeparation
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

def cueContrast (R : PhysicalGlobalData 15 1 Unit Unit) (t : ℝ) : ℝ :=
  R.W t original cue-R.W t replacement cue

theorem initial_cue_contrast (s : ℝ) (hs : 0 < s)
    {Ω : Type*} [MeasurableSpace Ω] (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) (use : Use) (sourceQuery high : Bool) (ω : Ω) :
    cueContrast ((experiment s hs G hG use sourceQuery high preparation).supportHistory ω) 0=2 := by
  rw [cueContrast,relation_initial,relation_initial]
  norm_num [initialRelation,original,replacement,cue]

variable {Ω : Type*} [MeasurableSpace Ω]
variable (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
  (hG : CompletedEquationGround G) (sourceQuery high : Bool) (ω : Ω)

theorem delay_preservation
    (hω : (experiment s hs G hG .original sourceQuery high
      preparation).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c,
      |((experiment s hs G hG .original sourceQuery high preparation).supportHistory ω).driver t
        c| ≤
        innovationAllowance) :
    20 < cueContrast ((experiment s hs G hG .original sourceQuery high preparation).supportHistory
      ω) delay := by
  have hD0 : 0 ≤ delay := (by norm_num : (0 : ℝ)≤99).trans delay_gt.le
  have hd := (delay_used_cue s hs G hG .original sourceQuery high ω hω hb original (Or.inl
    ⟨rfl,rfl⟩)).1
  have hb' := delay_unused_cue s hs G hG .original sourceQuery high ω hω hb
    delay ⟨hD0,le_rfl⟩ replacement (Or.inr rfl) (by simp [ordinaryInput,original,replacement])
  have hb0 : initialRelation replacement cue=6 := by norm_num
    [initialRelation,replacement,original,cue]
  rw [hb0] at hb'
  have hB : unusedWriteBill < (1/1000 : ℝ) := by norm_num
    [unusedWriteBill,epsilon,innovationAllowance]
  unfold cueContrast
  linarith [(abs_le.mp hb').2]

theorem delay_replacement
    (hω : (experiment s hs G hG .replacement sourceQuery high
      preparation).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c,
      |((experiment s hs G hG .replacement sourceQuery high preparation).supportHistory ω).driver
        t c| ≤
        innovationAllowance) :
    cueContrast ((experiment s hs G hG .replacement sourceQuery high preparation).supportHistory
      ω) delay < -18 := by
  have hD0 : 0 ≤ delay := (by norm_num : (0 : ℝ)≤99).trans delay_gt.le
  have hb' := (delay_used_cue s hs G hG .replacement sourceQuery high ω hω hb replacement
    (Or.inr ⟨rfl,rfl⟩)).1
  have hd := delay_unused_cue s hs G hG .replacement sourceQuery high ω hω hb
    delay ⟨hD0,le_rfl⟩ original (Or.inl rfl) (by simp [ordinaryInput,original,replacement])
  have hd0 : initialRelation original cue=8 := by norm_num [initialRelation,original,cue]
  rw [hd0] at hd
  have hB : unusedWriteBill < (1/1000 : ℝ) := by norm_num
    [unusedWriteBill,epsilon,innovationAllowance]
  unfold cueContrast
  linarith [(abs_le.mp hd).2]

theorem delay_little_change
    (hω : (experiment s hs G hG .none sourceQuery high
      preparation).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c,
      |((experiment s hs G hG .none sourceQuery high preparation).supportHistory ω).driver t c| ≤
        innovationAllowance) :
    |cueContrast ((experiment s hs G hG .none sourceQuery high preparation).supportHistory ω)
      delay-2| <
      errorBudget/1000 := by
  let R := (experiment s hs G hG .none sourceQuery high preparation).supportHistory ω
  have hD0 : 0 ≤ delay := (by norm_num : (0 : ℝ)≤99).trans delay_gt.le
  have hd := delay_unused_cue s hs G hG .none sourceQuery high ω hω hb
    delay ⟨hD0,le_rfl⟩ original (Or.inl rfl) (by simp [ordinaryInput])
  have hb' := delay_unused_cue s hs G hG .none sourceQuery high ω hω hb
    delay ⟨hD0,le_rfl⟩ replacement (Or.inr rfl) (by simp [ordinaryInput])
  have hd0 : initialRelation original cue=8 := by norm_num [initialRelation,original,cue]
  have hb0 : initialRelation replacement cue=6 := by norm_num
    [initialRelation,replacement,original,cue]
  rw [hd0] at hd
  rw [hb0] at hb'
  have htri : |cueContrast R delay-2| ≤ |R.W delay original cue-8|+|R.W delay replacement cue-6|
    := by
    have h := abs_sub (R.W delay original cue-8) (R.W delay replacement cue-6)
    convert h using 1 ; unfold cueContrast ; congr 1 ; ring
  exact (htri.trans (by linarith)).trans_lt unusedWriteBill_small

end
end MindFormal.RetellingSeparation
