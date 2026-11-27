import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.CueQuestionInputs
import MindFormal.Example.RetellingSeparation.Symmetric.RegularCueWeights
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.RetellingSeparation.Symmetric
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω]
variable (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
  (hG : CompletedEquationGround G) (use : Use) (high : Bool) (ω : Ω)
local notation "ℰ" => experiment s hs G hG use false high preparation
local notation "ℛ" => StateExperiment.supportHistory ℰ ω
local notation "J" => questionJ s hs G hG use false high ω

theorem regular_cue_question_targets
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (hu : use = Use.original ∨ use = Use.replacement ∨ use = Use.none)
    (t : ℝ) (ht : t ∈ Icc delay 100) :
    pool 1 (J t) < 62 ∧
      18/125 ≤ normalizedTarget 1 (1/1000) (J t) cue ∧
      12/25 ≤ normalizedTarget 1 (1/1000) (J t) event ∧
      ∀ i, i=original ∨ i=replacement → normalizedTarget 1 (1/1000) (J t) i ≤ 3/10 := by
  have hz : (ℛ).x t cue ∈ Icc (0 : ℝ) (8/25) :=
    ⟨((ℛ).realPath t).property.1 cue,
      (question_closed_activity_bounds s hs G hG use false high ω hω hb t ht).1⟩
  have h0 (i : Contents) : 0 ≤ J t i := le_max_right _ _
  have hbg := cue_off_J s hs G hG use high ω hω hb t ht
  have hq := question_query_bounds s hs G hG use false high ω hω hb t ht
  change 9-errorBudget ≤ J t cue ∧ J t cue ≤ 10+errorBudget at hq
  have he := cue_event_J_bounds s hs G hG use high ω hω hb t ht
  have hw := regular_cue_weights s hs G hG use false high ω hω hb hu t ht
  have hsum : J t original+J t replacement ≤ (261/5)*(ℛ).x t cue+2*errorBudget := by
    rcases hw with ⟨hd,hbb⟩ | ⟨hd,hbb⟩
    · have hdJ := cue_detail_J_upper s hs G hG use high ω hω hb t ht original
        (Or.inl rfl) (by norm_num : (0 : ℝ)≤381/10) hd
      have hbJ := cue_detail_J_upper s hs G hG use high ω hω hb t ht replacement
        (Or.inr rfl) (by norm_num : (0 : ℝ)≤81/10) hbb
      linarith [hz.1]
    · have hdJ := cue_detail_J_upper s hs G hG use high ω hω hb t ht original
        (Or.inl rfl) (by norm_num : (0 : ℝ)≤81/10) hd
      have hbJ := cue_detail_J_upper s hs G hG use high ω hω hb t ht replacement
        (Or.inr rfl) (by norm_num : (0 : ℝ)≤381/10) hbb
      linarith [hz.1]
  have hp := cue_pool_estimates (J t) hz h0 hbg hq he hsum
  refine ⟨hp.1,hp.2.1,hp.2.2,?_⟩
  intro i hi
  have hwi : (ℛ).W t i cue ≤ 381/10 := by
    rcases hi with rfl | rfl <;> rcases hw with ⟨hd,hbb⟩ | ⟨hd,hbb⟩ <;> linarith
  have hJi := cue_detail_J_upper s hs G hG use high ω hω hb t ht i hi
    (by norm_num : (0 : ℝ)≤381/10) hwi
  apply cue_detail_target_upper (J t) hz h0 hbg hq.1 _ i hi hJi
  linarith [he.1,hz.1]

theorem question_target_read (sourceQuery : Bool)
    (hω : (experiment s hs G hG use sourceQuery high
      preparation).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c,
      |(StateExperiment.supportHistory (experiment s hs G hG use sourceQuery high preparation)
        ω).driver t c| ≤
        innovationAllowance)
    (t : ℝ) (ht : t ∈ Ico delay 100) (i : Contents) :
    (StateExperiment.supportHistory (experiment s hs G hG use sourceQuery high preparation)
      ω).target i t=
      normalizedTarget 1 (1/1000) (questionJ s hs G hG use sourceQuery high ω t) i := by
  have hJ : questionJ s hs G hG use sourceQuery high ω t=
      transformed s hs G hG use sourceQuery high ω t := by
    funext k
    exact questionJ_actual s hs G hG use sourceQuery high ω hω hb t ht k
  rw [hJ,target_read]

end
end MindFormal.RetellingSeparation.Symmetric
