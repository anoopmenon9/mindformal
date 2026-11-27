import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.DelayTargets
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.RetellingSeparation.Symmetric
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

theorem initial_background_activity (i : Contents) (hi : background i) :
    initialActivity i ≤ 1/5 := by
  simp only [initialActivity,hi.1,hi.2.1,hi.2.2,or_self,ite_false]
  split_ifs <;> norm_num

variable {Ω : Type*} [MeasurableSpace Ω]
variable (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
  (hG : CompletedEquationGround G) (use : Use) (sourceQuery high : Bool) (ω : Ω)
local notation "ℰ" => experiment s hs G hG use sourceQuery high preparation
local notation "ℛ" => StateExperiment.supportHistory ℰ ω

theorem delay_event_activity
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    {H : ℝ} (hH : 0 ≤ H) (hD : H < delay)
    (hq : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, (ℛ).pulse t i = if i = event then 1 else 0)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) H) :
    3/4-4*innovationAllowance ≤ (ℛ).x t event := by
  have hDH : delay < (horizon:ℝ) := by norm_num [delay,questionLength,epsilon,horizon]
  have hξ (u : ℝ) (hu : u ∈ Icc (0:ℝ) t) :
      |(ℛ).driver u.toNNReal (.inr (.inl event))-(ℛ).driver 0 (.inr (.inl event))| ≤
        2*innovationAllowance := by
    have huH := Real.toNNReal_le_iff_le_coe.mpr (hu.2.trans (ht.2.trans (hD.trans hDH).le))
    have h1 := hb u.toNNReal huH (.inr (.inl event))
    have h0 := hb 0 (by norm_num [horizon]) (.inr (.inl event))
    exact (abs_sub _ _).trans (by linarith [h1,h0])
  have he := (ℛ).activity_from_bounds event (a:=0) le_rfl ht.1
    (lo:=4/5) (hi:=1) (b:=2*innovationAllowance)
    (by norm_num) (by norm_num) (by norm_num) (by positivity [allowance_pos])
    (fun u hu ↦ ⟨delay_event_target s hs G hG use sourceQuery high ω hω hb hH hD hq u
      ⟨hu.1.le,hu.2.trans ht.2⟩,by
        have hh := (ℛ).target_bounds event u
        linarith [(ℛ).data.activity.g_pos]⟩) (by simpa using hξ)
  rw [experiment_initial] at he
  change referenceActivity (ℛ).data.activity.ν (4/5) (3/4) (t-0)-2*(2*innovationAllowance) ≤
    (ℛ).x t event ∧ _ at he
  have hExp : Real.exp (-(ℛ).data.activity.ν*t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (ℛ).data.activity.ν_pos.le) ht.1)
  simp only [referenceActivity,sub_zero] at he
  linarith [he.1]

theorem delay_detail_activity_upper
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    {H : ℝ} (hH : 0 ≤ H) (hD : H < delay)
    (hq : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, (ℛ).pulse t i = if i = event then 1 else 0)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) H) (i : Contents) (hi : i = original ∨ i = replacement) :
    (ℛ).x t i ≤ 4/25+4*innovationAllowance := by
  have hDH : delay < (horizon:ℝ) := by norm_num [delay,questionLength,epsilon,horizon]
  have hξ (u : ℝ) (hu : u ∈ Icc (0:ℝ) t) :
      |(ℛ).driver u.toNNReal (.inr (.inl i))-(ℛ).driver 0 (.inr (.inl i))| ≤
        2*innovationAllowance := by
    have huH := Real.toNNReal_le_iff_le_coe.mpr (hu.2.trans (ht.2.trans (hD.trans hDH).le))
    have h1 := hb u.toNNReal huH (.inr (.inl i))
    have h0 := hb 0 (by norm_num [horizon]) (.inr (.inl i))
    exact (abs_sub _ _).trans (by linarith [h1,h0])
  have he := (ℛ).activity_from_bounds i (a:=0) le_rfl ht.1
    (lo:=0) (hi:=4/25) (b:=2*innovationAllowance)
    (by norm_num) (by norm_num) (by norm_num) (by positivity [allowance_pos])
    (fun u hu ↦ ⟨((ℛ).target_bounds i u).1,
      delay_detail_target_upper s hs G hG use sourceQuery high ω hω hb hH hD hq u
        ⟨hu.1.le,hu.2.trans ht.2⟩ i hi⟩) (by simpa using hξ)
  have hi0 : initialActivity i=3/20 := by
    rcases hi with rfl | rfl <;> norm_num [initialActivity,event,original,replacement]
  rw [experiment_initial] at he
  change _ ∧ (ℛ).x t i ≤ referenceActivity (ℛ).data.activity.ν (4/25) (initialActivity i) (t-0)+
    2*(2*innovationAllowance) at he
  rw [hi0] at he
  simp only [referenceActivity,sub_zero] at he
  linarith [he.2,Real.exp_pos (-(ℛ).data.activity.ν*t)]

theorem delay_other_activity
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    {H : ℝ} (hH : 0 ≤ H) (hD : H < delay)
    (hq : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, (ℛ).pulse t i = if i = event then 1 else 0)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) H) (i : Contents) (hi : i ≠ event) :
    (ℛ).x t i ≤ 1/5+8*innovationAllowance := by
  by_cases hd : i=original ∨ i=replacement
  · have hh := delay_detail_activity_upper s hs G hG use sourceQuery high ω hω hb hH hD hq t ht i hd
    linarith [allowance_pos]
  · have hibg : background i := ⟨hi,not_or.mp hd⟩
    have he := delay_background_activity s hs G hG use sourceQuery high ω hω hb hH hD hq t ht i hibg
    have hi0 := initial_background_activity i hibg
    have hi0' : 0 ≤ initialActivity i := preparedState_physical.1 i
    have hExp : Real.exp (-(ℛ).data.activity.ν*t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (ℛ).data.activity.ν_pos.le) ht.1)
    have hp := mul_le_mul_of_nonneg_left hExp hi0'
    linarith

end
end MindFormal.RetellingSeparation.Symmetric
