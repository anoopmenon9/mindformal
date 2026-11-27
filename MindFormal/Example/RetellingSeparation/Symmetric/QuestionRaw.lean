import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.QuestionInput
import MindFormal.Example.RetellingSeparation.Symmetric.QuestionFocus
import MindFormal.Example.RetellingSeparation.Symmetric.QuestionPrediction
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.RetellingSeparation.Symmetric
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem questionCue_cases (b : Bool) : questionCue b=cue ∨ questionCue b=source := by
  cases b <;> simp [questionCue]

theorem questionCue_background (b : Bool) : background (questionCue b) := by
  cases b <;> norm_num [questionCue,background,cue,source,event,original,replacement]

theorem questionCue_not_primary (b : Bool) : questionCue b ≠ primary := by
  cases b <;> norm_num [questionCue,cue,source,primary]

variable {Ω : Type*} [MeasurableSpace Ω]
variable (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
  (hG : CompletedEquationGround G) (use : Use) (sourceQuery high : Bool) (ω : Ω)
local notation "ℰ" => experiment s hs G hG use sourceQuery high preparation
local notation "ℛ" => StateExperiment.supportHistory ℰ ω

/-- Continuous query observations, including the endpoint before its
native selection has been proved. Strict-prefix observations equal these. -/
def questionRaw (t : ℝ) (i : Contents) : ℝ :=
  drive (questionInput sourceQuery high t i) (if i=event then 1 else 0)
    (mindValue ((ℛ).state t) i)-1+∑ k,(ℛ).W t i k*(ℛ).x t k

def questionJ (t : ℝ) (i : Contents) : ℝ :=
  max (questionRaw s hs G hG use sourceQuery high ω t i) 0

theorem questionRaw_continuous (i : Contents) :
    Continuous (fun t ↦ questionRaw s hs G hG use sourceQuery high ω t i) := by
  have hv : Continuous (fun t ↦ (ℛ).v t i 0 ()) := by
    unfold PhysicalGlobalData.v mindValue
    fun_prop
  have hu : Continuous (fun t ↦ questionInput sourceQuery high t i) := by
    unfold questionInput
    split_ifs <;> fun_prop
  have hd : Continuous (fun t ↦ drive (questionInput sourceQuery high t i)
      (if i=event then 1 else 0) (mindValue ((ℛ).state t) i)) :=
    (hu.add continuous_const).mul
      (continuous_const.add ((Saturation.magnitude_lipschitz.continuous.comp hv).div_const 10))
  apply (hd.sub continuous_const).add
  apply continuous_finsetSum
  intro k _
  unfold PhysicalGlobalData.W PhysicalGlobalData.x mindRelation mindActivity
  fun_prop

theorem questionRaw_actual
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Ico delay 100) (i : Contents) :
    questionRaw s hs G hG use sourceQuery high ω t i=
      actualRaw s hs G hG use sourceQuery high ω t i := by
  have ht0 : 0 ≤ t :=
    (by norm_num [delay,questionLength,epsilon] : (0 : ℝ)≤delay).trans ht.1
  unfold questionRaw actualRaw
  rw [actual_question_input s hs G hG use sourceQuery high ω hω t ⟨ht.1,ht.2.le⟩,
    question_native_focus s hs G hG use sourceQuery high ω hω hb t ⟨ht0,ht.2⟩ i]

theorem questionJ_actual
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Ico delay 100) (i : Contents) :
    questionJ s hs G hG use sourceQuery high ω t i=
      transformed s hs G hG use sourceQuery high ω t i := by
  rw [questionJ,questionRaw_actual s hs G hG use sourceQuery high ω hω hb t ht i,
    transformed,inputs_read]

theorem question_query_bounds
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc delay 100) :
    9-errorBudget ≤ questionJ s hs G hG use sourceQuery high ω t (questionCue sourceQuery) ∧
      questionJ s hs G hG use sourceQuery high ω t (questionCue sourceQuery) ≤ 10+errorBudget := by
  have hq := questionCue_background sourceQuery
  have hpred := abs_lt.mp (question_zero_row_prediction s hs G hG use sourceQuery high ω hω hb
    t ht (questionCue sourceQuery) (questionCue_cases sourceQuery))
  have hu : questionInput sourceQuery high t (questionCue sourceQuery)=10 := by
    simp [questionInput,hq.1,questionCue_not_primary]
  have hdrive := drive_bounds (u:=10) (q:=0) (by norm_num) (by norm_num)
    (mindValue ((ℛ).state t) (questionCue sourceQuery))
  have hE : 0 < errorBudget := by norm_num [errorBudget,epsilon]
  unfold questionJ questionRaw
  rw [hu,ite_eq_right hq.1]
  exact ⟨(by linarith : 9-errorBudget ≤ _).trans (le_max_left _ _),
    max_le (by linarith) (by linarith)⟩

end
end MindFormal.RetellingSeparation.Symmetric
