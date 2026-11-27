import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.QuestionWeights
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

theorem regular_cue_weights
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (hu : use = Use.original ∨ use = Use.replacement ∨ use = Use.none)
    (t : ℝ) (ht : t ∈ Icc delay 100) :
    ((ℛ).W t original cue ≤ 381/10 ∧ (ℛ).W t replacement cue ≤ 81/10) ∨
      ((ℛ).W t original cue ≤ 81/10 ∧ (ℛ).W t replacement cue ≤ 381/10) := by
  have hE : errorBudget/1000 < (1/100 : ℝ) := by norm_num [errorBudget,epsilon]
  have hd0 : initialRelation original cue=7 := by norm_num [initialRelation,original,cue]
  have hb0 : initialRelation replacement cue=7 := by
    norm_num [initialRelation,replacement,original,cue]
  rcases hu with hp | hr | hn
  · have hd := (question_used_cue_weight s hs G hG use sourceQuery high ω hω hb t ht original
      (Or.inl ⟨hp,rfl⟩)).2
    have hbb := abs_lt.mp (question_unused_cue_weight s hs G hG use sourceQuery high ω hω hb t ht
      replacement (Or.inr rfl) (by
        intro u _
        rw [hp]
        norm_num [ordinaryInput,replacement,original]))
    rw [hb0] at hbb
    exact Or.inl ⟨by linarith,by linarith⟩
  · have hbb := (question_used_cue_weight s hs G hG use sourceQuery high ω hω hb t ht replacement
      (Or.inr ⟨hr,rfl⟩)).2
    have hd := abs_lt.mp (question_unused_cue_weight s hs G hG use sourceQuery high ω hω hb t ht
      original (Or.inl rfl) (by
        intro u _
        rw [hr]
        norm_num [ordinaryInput,replacement,original]))
    rw [hd0] at hd
    exact Or.inr ⟨by linarith,by linarith⟩
  · have hd := abs_lt.mp (question_unused_cue_weight s hs G hG use sourceQuery high ω hω hb t ht
      original (Or.inl rfl) (by intro u _; rw [hn]; rfl))
    have hbb := abs_lt.mp (question_unused_cue_weight s hs G hG use sourceQuery high ω hω hb t ht
      replacement (Or.inr rfl) (by intro u _; rw [hn]; rfl))
    rw [hd0] at hd
    rw [hb0] at hbb
    exact Or.inl ⟨by linarith,by linarith⟩

end
end MindFormal.RetellingSeparation.Symmetric
