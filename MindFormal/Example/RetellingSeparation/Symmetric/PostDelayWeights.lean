import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.PostDelayRelations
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
  (hG : CompletedEquationGround G) (use : Use) (sourceQuery high : Bool) (ω : Ω)
local notation "ℰ" => experiment s hs G hG use sourceQuery high preparation
local notation "ℛ" => StateExperiment.supportHistory ℰ ω

theorem regular_detail_entry
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (hu : use = Use.original ∨ use = Use.replacement ∨ use = Use.none)
    (i : Contents) (hi : i = original ∨ i = replacement) : |(ℛ).W delay i cue| < 39 := by
  by_cases hused : (use = Use.original ∧ i = original) ∨ (use = Use.replacement ∧ i = replacement)
  · have hh := delay_used_cue s hs G hG use sourceQuery high ω hω hb i hused
    rw [abs_of_pos (by linarith [hh.1])]
    linarith [hh.2]
  · have hzero : ∀ u ∈ Ico (0 : ℝ) delay,ordinaryInput use u i = 0 := by
      intro u _
      rcases hu with hp | hr | hn
      · have hid : i ≠ original := fun he ↦ hused (Or.inl ⟨hp,he⟩)
        simp [hp,ordinaryInput,hid]
      · have hib : i ≠ replacement := fun he ↦ hused (Or.inr ⟨hr,he⟩)
        simp [hr,ordinaryInput,hib]
      · simp [hn,ordinaryInput]
    have hh := delay_unused_cue s hs G hG use sourceQuery high ω hω hb delay
      ⟨by norm_num [delay,questionLength,epsilon],le_rfl⟩ i hi hzero
    have he : |(ℛ).W delay i cue| ≤ unusedWriteBill+8 := by
      have ha := abs_add_le ((ℛ).W delay i cue-initialRelation i cue) (initialRelation i cue)
      rw [sub_add_cancel] at ha
      linarith [initialRelation_bound i cue]
    have hn : unusedWriteBill+8 < (39 : ℝ) := by norm_num
      [unusedWriteBill,epsilon,innovationAllowance]
    exact he.trans_lt hn

theorem postdelay_regular_cue_weights
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (hu : use = Use.original ∨ use = Use.replacement ∨ use = Use.none)
    {t : ℝ} (ht : t ∈ Icc delay horizon)
    (hq : ∀ u ∈ Icc (0 : ℝ) t, ∀ i, (ℛ).pulse u i = if i = event then 1 else 0) :
    ((ℛ).W t original cue ≤ 191/5 ∧ (ℛ).W t replacement cue ≤ 41/5) ∨
      ((ℛ).W t original cue ≤ 41/5 ∧ (ℛ).W t replacement cue ≤ 191/5) := by
  have hd := abs_lt.mp (detail_cue_preserved_after_delay s hs G hG use sourceQuery high ω hω hb ht
    hq
    original (Or.inl rfl) (regular_detail_entry s hs G hG use sourceQuery high ω hω hb hu original
      (Or.inl rfl)))
  have hbb := abs_lt.mp (detail_cue_preserved_after_delay s hs G hG use sourceQuery high ω hω hb
    ht hq
    replacement (Or.inr rfl) (regular_detail_entry s hs G hG use sourceQuery high ω hω hb hu
      replacement (Or.inr rfl)))
  have hw := regular_cue_weights s hs G hG use sourceQuery high ω hω hb hu delay
    ⟨le_rfl,by norm_num [delay,questionLength,epsilon]⟩
  have hn : errorBudget/100 < (1/10 : ℝ) := by norm_num [errorBudget,epsilon]
  rcases hw with hw | hw
  · exact Or.inl ⟨by linarith [hw.1],by linarith [hw.2]⟩
  · exact Or.inr ⟨by linarith [hw.1],by linarith [hw.2]⟩

end
end MindFormal.RetellingSeparation.Symmetric
