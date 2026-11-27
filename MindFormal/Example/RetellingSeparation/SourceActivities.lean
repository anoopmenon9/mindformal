import MindFormal.Example.RetellingSeparation.SourceQuestionInputs
import MindFormal.Example.RetellingSeparation.SettledQuestion
import MindFormal.Run.RetellingSeparation.EndpointBounds
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.RetellingSeparation
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω]
variable (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
  (hG : CompletedEquationGround G) (use : Use) (high : Bool) (ω : Ω)
local notation "ℰ" => experiment s hs G hG use true high preparation
local notation "ℛ" => StateExperiment.supportHistory ℰ ω

theorem source_query_settled
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc (delay + 10 * epsilon) 100) : 23/100 < (ℛ).x t source := by
  have hh := question_settled_floor s hs G hG use true high ω hb source
    (lo:=6/25) (by constructor <;> norm_num) (by
      intro u hu
      rw [question_target_read s hs G hG use high ω true hω hb u hu source]
      exact (source_question_targets s hs G hG use high ω hω hb u ⟨hu.1,hu.2.le⟩).2.1) t ht
  have hn : 4*innovationAllowance < (1/100000 : ℝ) := by norm_num [innovationAllowance,epsilon]
  linarith

theorem source_question_activity_bounds
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc delay 100) :
    14/25-4*innovationAllowance ≤ (ℛ).x t event ∧
      ∀ i, i ≠ event → (ℛ).x t i ≤ 8/25+8*innovationAllowance := by
  have hD0 : 0 ≤ delay := by norm_num [delay,questionLength,epsilon]
  have hDH : delay ≤ horizon := by norm_num [delay,questionLength,epsilon,horizon]
  have hxD := delay_activity_bounds s hs G hG use true high ω hω hb delay ⟨hD0,le_rfl⟩
  have hn : 8*innovationAllowance < (1/1000 : ℝ) := by norm_num [innovationAllowance,epsilon]
  have hnoise (u : ℝ) (hu : u ∈ Icc (0 : ℝ) t) (i : Contents) :
      |(ℛ).driver u.toNNReal (.inr (.inl i))| ≤ innovationAllowance :=
    hb u.toNNReal (Real.toNNReal_le_iff_le_coe.mpr
      (hu.2.trans (ht.2.trans (by norm_num [horizon])))) _
  have htargets (u : ℝ) (hu : u ∈ Ico delay t) :=
    source_question_targets s hs G hG use high ω hω hb u ⟨hu.1,hu.2.le.trans ht.2⟩
  constructor
  · by_cases hEq : t=delay
    · subst t
      linarith [hxD.1]
    · have hDt : delay < t := lt_of_le_of_ne ht.1 (Ne.symm hEq)
      have hh := activity_interval_endpoint (ℛ) event hD0 hDt
        (lo:=14/25) (hi:=2) (by norm_num) (by norm_num) (by norm_num) allowance_pos.le
        (by
          have hc := (activity_cap s hs G hG use true high ω hb delay ⟨hD0,hDH⟩ event).2
          change (ℛ).x delay event ∈ Icc (14/25) 2
          exact ⟨by linarith [hxD.1],by linarith⟩)
        (fun u hu ↦ hnoise u hu event) (by
          intro u hu
          have hread := question_target_read s hs G hG use high ω true hω hb u
            ⟨hu.1,hu.2.trans_le ht.2⟩ event
          refine ⟨?_,by linarith [((ℛ).target_bounds event u).2,(ℛ).data.activity.g_pos]⟩
          rw [hread]
          exact (htargets u hu).2.2.1)
      change 14/25-4*innovationAllowance ≤ (ℛ).x t event ∧ _ at hh
      exact hh.1
  · intro i hi
    by_cases hd : i=original ∨ i=replacement
    · by_cases hEq : t=delay
      · subst t
        linarith [hxD.2 i hi]
      · have hDt : delay < t := lt_of_le_of_ne ht.1 (Ne.symm hEq)
        have hh := activity_interval_endpoint (ℛ) i hD0 hDt
          (lo:=0) (hi:=8/25) (by norm_num) (by norm_num) (by norm_num) allowance_pos.le
          (by
            change (ℛ).x delay i ∈ Icc (0 : ℝ) (8/25)
            exact ⟨((ℛ).realPath delay).property.1 i,by linarith [hxD.2 i hi]⟩)
          (fun u hu ↦ hnoise u hu i) (by
            intro u hu
            have hread := question_target_read s hs G hG use high ω true hω hb u
              ⟨hu.1,hu.2.trans_le ht.2⟩ i
            refine ⟨((ℛ).target_bounds i u).1,?_⟩
            rw [hread]
            linarith [(htargets u hu).2.2.2 i hd])
        change _ ∧ (ℛ).x t i ≤ 8/25+4*innovationAllowance at hh
        linarith [hh.2,allowance_pos]
    · have hbg : background i := ⟨hi,not_or.mp hd⟩
      have hclosed := question_closed_activity_bounds s hs G hG use true high ω hω hb t ht
      by_cases hiq : i=source
      · subst i
        have hxq : (ℛ).x t source ≤ 8/25 := hclosed.1
        linarith [allowance_pos]
      · have hx := hclosed.2 i hbg hiq
        linarith

end
end MindFormal.RetellingSeparation
