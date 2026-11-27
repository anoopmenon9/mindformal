import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.CueQuestionTargets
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

theorem question_activity_reference
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Ico delay 100) (i : Contents) {lo hi : ℝ}
    (hlo : 0 ≤ lo) (hhi : 0 ≤ hi) (hlh : lo ≤ hi)
    (hT : ∀ u ∈ Ioc delay t, lo ≤ (ℛ).target i u ∧ (ℛ).target i u ≤ hi) :
    referenceActivity (ℛ).data.activity.ν lo ((ℛ).x delay i) (t-delay)-4*innovationAllowance ≤ 
      (ℛ).x t i ∧
      (ℛ).x t i ≤ referenceActivity (ℛ).data.activity.ν hi ((ℛ).x delay i)
        (t-delay)+4*innovationAllowance := by
  have hD0 : 0 ≤ delay := by norm_num [delay,questionLength,epsilon]
  have htH : t ≤ horizon := ht.2.le.trans (by norm_num [horizon])
  have hh := (ℛ).activity_from_bounds i hD0 ht.1 hlo hhi hlh
    (b:=2*innovationAllowance) (by positivity [allowance_pos]) hT (by
      intro u hu
      exact (abs_sub _ _).trans (by
        linarith [hb u.toNNReal (Real.toNNReal_le_iff_le_coe.mpr (hu.2.trans htH)) (.inr (.inl i)),
          hb delay.toNNReal (Real.toNNReal_le_iff_le_coe.mpr (ht.1.trans htH)) (.inr (.inl i))]))
  change referenceActivity (ℛ).data.activity.ν lo ((ℛ).x delay i) (t-delay)-
      2*(2*innovationAllowance) ≤ (ℛ).x t i ∧
    (ℛ).x t i ≤ referenceActivity (ℛ).data.activity.ν hi ((ℛ).x delay i) (t-delay)+
      2*(2*innovationAllowance) at hh
  constructor <;> linarith [hh.1,hh.2]

end
end MindFormal.RetellingSeparation.Symmetric
