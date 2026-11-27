import MindFormal.Example.RetellingSeparation.PostDelayRelations
import MindFormal.Example.RetellingSeparation.Switched.RegularCueWeights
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

theorem regular_detail_entry
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (hu : use = Use.switched)
    (i : Contents) (hi : i = original ∨ i = replacement) : |(ℛ).W delay i cue| < 39 := by
  subst use
  have hw := switched_delay_weights s hs G hG sourceQuery high ω hω hb
  rcases hi with rfl | rfl
  · rw [abs_of_nonneg (by linarith [hw.1])]
    linarith [hw.2.1]
  · rw [abs_of_pos (by linarith [hw.2.2.1])]
    linarith [hw.2.2.2]


theorem postdelay_regular_cue_weights
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (hu : use = Use.switched)
    {t : ℝ} (ht : t ∈ Icc delay horizon)
    (hq : ∀ u ∈ Icc (0 : ℝ) t, ∀ i, (ℛ).pulse u i = if i = event then 1 else 0) :
    ((ℛ).W t original cue ≤ 191/5 ∧ (ℛ).W t replacement cue ≤ 71/5) ∨
      ((ℛ).W t original cue ≤ 71/5 ∧ (ℛ).W t replacement cue ≤ 191/5) := by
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
end MindFormal.RetellingSeparation.Switched
