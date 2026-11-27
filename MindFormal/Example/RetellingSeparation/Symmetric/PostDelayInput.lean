import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.ReturnedInput
import MindFormal.Example.RetellingSeparation.Symmetric.BackgroundTargets
import MindFormal.Example.RetellingSeparation.Symmetric.CoreRemainder
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.RetellingSeparation.Symmetric
noncomputable section
open Set MeasureTheory RetainedClock
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

theorem inputRead_detail_after_delay (use : Use) (sourceQuery high : Bool)
    (t : ℝ) (ht : delay ≤ t) (h : FiniteActionHistory Contents)
    (i : Contents) (hi : i = original ∨ i = replacement) :
    inputRead use sourceQuery high t h i = 0 := by
  rcases hi with rfl | rfl <;> cases sourceQuery <;>
    simp [inputRead,not_lt.mpr ht,questionCue,event,primary,cue,source,
      original,replacement,promptOne,promptTwo]

variable {Ω : Type*} [MeasurableSpace Ω]
variable (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
  (hG : CompletedEquationGround G) (use : Use) (sourceQuery high : Bool) (ω : Ω)
local notation "ℰ" => experiment s hs G hG use sourceQuery high preparation
local notation "ℛ" => StateExperiment.supportHistory ℰ ω

theorem detail_drive_after_delay
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (t : ℝ) (ht : delay ≤ t)
    (hq : ∀ i, (ℛ).pulse t i = if i = event then 1 else 0)
    (i : Contents) (hi : i = original ∨ i = replacement) :
    (ℛ).data.drive ((ℛ).input t i) ((ℛ).pulse t i) (mindValue ((ℛ).state t) i) = 0 := by
  have ht0 : 0 ≤ t := (by norm_num [delay,questionLength,epsilon] : (0 : ℝ) ≤ delay).trans ht
  have hiE : i ≠ event := by rcases hi with rfl | rfl <;> norm_num [original,replacement,event]
  change drive _ _ _ = 0
  rw [actual_inputRead s hs G hG use sourceQuery high ω hω t ht0,
    inputRead_detail_after_delay use sourceQuery high t ht _ i hi,hq i,ite_eq_right hiE]
  simp [drive]

theorem detail_target_after_delay
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc delay horizon)
    (hq : ∀ i, (ℛ).pulse t i = if i = event then 1 else 0)
    (i : Contents) (hi : i = original ∨ i = replacement) (hw : |(ℛ).W t i cue| ≤ 40) :
    (ℛ).target i t ≤ 40*(ℛ).x t cue+8*(ℛ).x t source+10^5*epsilon := by
  have htH : t ∈ Icc (0 : ℝ) horizon :=
    ⟨(by norm_num [delay,questionLength,epsilon] : (0 : ℝ) ≤ delay).trans ht.1,ht.2⟩
  have hx := activity_cap s hs G hG use sourceQuery high ω hb t htH
  let X := (ℛ).x t cue+epsilon*((ℛ).x t original+(ℛ).x t replacement)
  have hX0 : 0 ≤ X := add_nonneg (hx cue).1
    (mul_nonneg epsilon_pos.le (add_nonneg (hx original).1 (hx replacement).1))
  have hp := mul_le_mul_of_nonneg_right ((le_abs_self _).trans hw) hX0
  have hQ := (le_abs_self _).trans (core_remainder_bound s hs G hG use sourceQuery high ω hb t htH i
    (Or.inr hi))
  have hpred : (∑ k,(ℛ).W t i k*(ℛ).x t k) ≤
      40*(ℛ).x t cue+8*(ℛ).x t source+10^5*epsilon := by
    rw [prediction_reduction]
    change (ℛ).W t i cue*X+_ ≤ _
    have hε := mul_le_mul_of_nonneg_left
      (show (ℛ).x t original+(ℛ).x t replacement ≤ 202/100 by linarith [(hx original).2,(hx
        replacement).2])
      epsilon_pos.le
    have hn : 40*epsilon*(202/100)+20*epsilon+100*innovationAllowance < 10^5*epsilon := by
      norm_num [epsilon,innovationAllowance]
    dsimp only [X] at hp
    nlinarith
  apply actual_target_le_raw_upper s hs G hG use sourceQuery high ω t i
  · exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) (hx cue).1)
      (mul_nonneg (by norm_num) (hx source).1)) (by positivity [epsilon_pos])
  · have hd := detail_drive_after_delay s hs G hG use sourceQuery high ω hω t ht.1 hq i hi
    change drive ((ℛ).input t i) ((ℛ).pulse t i) (mindValue ((ℛ).state t) i) = 0 at hd
    unfold actualRaw
    rw [hd]
    linarith

end
end MindFormal.RetellingSeparation.Symmetric
