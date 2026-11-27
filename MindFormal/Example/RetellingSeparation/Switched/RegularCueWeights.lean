import MindFormal.Example.RetellingSeparation.SwitchedDelay
import MindFormal.Example.RetellingSeparation.QuestionWeights
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.RetellingSeparation.Switched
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
    (hu : use = Use.switched)
    (t : ℝ) (ht : t ∈ Icc delay 100) :
    ((ℛ).W t original cue ≤ 381/10 ∧ (ℛ).W t replacement cue ≤ 141/10) ∨
      ((ℛ).W t original cue ≤ 141/10 ∧ (ℛ).W t replacement cue ≤ 381/10) := by
  subst use
  have hw := switched_delay_weights s hs G hG sourceQuery high ω hω hb
  have hd := abs_le.mp (question_relation_change s hs G hG Use.switched sourceQuery high ω hb t ht
    original cue)
  have hbb := abs_le.mp (question_relation_change s hs G hG Use.switched sourceQuery high ω hb t
    ht replacement cue)
  have hn : queryWriteBill < (1/100 : ℝ) := by norm_num [queryWriteBill,epsilon,innovationAllowance]
  exact Or.inr ⟨by linarith [hw.2.1],by linarith [hw.2.2.2]⟩

end
end MindFormal.RetellingSeparation.Switched
