import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.PostDelayInput
import MindFormal.Example.RetellingSeparation.Symmetric.ReturnedInput
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.RetellingSeparation.Symmetric
noncomputable section
open Set MeasureTheory RetainedClock
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

def trigger (i : Contents) : Prop :=
  i = cue ∨ i = source ∨ i = promptOne ∨ i = promptTwo

def calendarChoice (b : Bool) (t : ℝ) : Contents :=
  if t < 150 then questionCue b else if t < 250 then promptOne else promptTwo

theorem calendarChoice_trigger (b : Bool) (t : ℝ) : trigger (calendarChoice b t) := by
  unfold calendarChoice
  split_ifs <;> cases b <;> simp [trigger,questionCue]

theorem trigger_background {i : Contents} (hi : trigger i) : background i ∧ ¬ratingMotor i ∧ i ≠
  primary := by
  rcases hi with rfl | rfl | rfl | rfl <;>
    norm_num [background,ratingMotor,cue,source,promptOne,promptTwo,event,original,replacement,
      highOne,lowOne,highTwo,lowTwo,primary]

theorem inputRead_after_delay_off (use : Use) (b high : Bool) (t : ℝ)
    (ht : delay ≤ t) (h : FiniteActionHistory Contents) (i : Contents)
    (he : i ≠ event) (hp : i ≠ primary) (hc : i ≠ calendarChoice b t) :
    inputRead use b high t h i = 0 := by
  have hnq : ¬(delay ≤ t ∧ t < 100+questionLength ∧ nextIndex h = 1 ∧ i = questionCue b) := by
    rintro ⟨_,ht',_,rfl⟩
    have ht150 : t < 150 := by
      have hq : questionLength < 1 := by norm_num [questionLength,epsilon]
      linarith
    exact hc (by simp [calendarChoice,ht150])
  have hn1 : ¬(200-questionLength ≤ t ∧ t < 200+questionLength ∧ nextIndex h = 2 ∧ i = promptOne)
    := by
    rintro ⟨ht0,ht1,_,rfl⟩
    have hq : questionLength < 1 := by norm_num [questionLength,epsilon]
    have ht150 : ¬t < 150 := by linarith
    have ht250 : t < 250 := by linarith
    exact hc (by simp [calendarChoice,ht150,ht250])
  have hn2 : ¬(300-questionLength ≤ t ∧ t < 300+questionLength ∧ nextIndex h = 3 ∧ i = promptTwo)
    := by
    rintro ⟨ht0,_,_,rfl⟩
    have hq : questionLength < 1 := by norm_num [questionLength,epsilon]
    have ht150 : ¬t < 150 := by linarith
    have ht250 : ¬t < 250 := by linarith
    exact hc (by simp [calendarChoice,ht150,ht250])
  have hqzero : (if delay ≤ t ∧ t < 100+questionLength ∧ nextIndex h = 1 then
      (if i = questionCue b then (10 : ℝ) else 0) else 0) = 0 := by
    split_ifs with h1 h2
    · exact (hnq ⟨h1.1,h1.2.1,h1.2.2,h2⟩).elim
    · rfl
    · rfl
  have h1zero : (if 200-questionLength ≤ t ∧ t < 200+questionLength ∧ nextIndex h = 2 then
      (if i = promptOne then (10 : ℝ) else 0) else 0) = 0 := by
    split_ifs with h1 h2
    · exact (hn1 ⟨h1.1,h1.2.1,h1.2.2,h2⟩).elim
    · rfl
    · rfl
  have h2zero : (if 300-questionLength ≤ t ∧ t < 300+questionLength ∧ nextIndex h = 3 then
      (if i = promptTwo then (10 : ℝ) else 0) else 0) = 0 := by
    split_ifs with h1 h2
    · exact (hn2 ⟨h1.1,h1.2.1,h1.2.2,h2⟩).elim
    · rfl
    · rfl
  simp only [inputRead,ite_eq_right he,ite_eq_right hp,not_lt.mpr ht,ite_false,hqzero,h1zero,h2zero,
    add_zero,ite_self]

theorem inputRead_after_delay_le_ten (use : Use) (b high : Bool) (t : ℝ)
    (ht : delay ≤ t) (h : FiniteActionHistory Contents) (i : Contents)
    (he : i ≠ event) (hp : i ≠ primary) : inputRead use b high t h i ≤ 10 := by
  by_cases hout : 0 ≤ t ∧ t ≤ horizon ∧ (t = 0 ∨ nextIndex h ≠ 0)
  · rw [inputRead,ite_eq_left hout,ite_eq_right he,ite_eq_right hp,ite_eq_right (not_lt.mpr ht)]
    split_ifs <;> norm_num at * <;> omega
  · simp [inputRead,hout]

variable {Ω : Type*} [MeasurableSpace Ω]
variable (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
  (hG : CompletedEquationGround G) (use : Use) (sourceQuery high : Bool) (ω : Ω)
local notation "ℰ" => experiment s hs G hG use sourceQuery high preparation
local notation "ℛ" => StateExperiment.supportHistory ℰ ω

theorem actual_off_choice_input
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (t : ℝ) (ht : delay ≤ t) (i : Contents) (he : i ≠ event) (hp : i ≠ primary)
    (hc : i ≠ calendarChoice sourceQuery t) : (ℛ).input t i = 0 := by
  have ht0 : 0 ≤ t := (by norm_num [delay,questionLength,epsilon] : (0 : ℝ) ≤ delay).trans ht
  rw [actual_inputRead s hs G hG use sourceQuery high ω hω t ht0]
  exact inputRead_after_delay_off use sourceQuery high t ht _ i he hp hc

theorem actual_choice_input_upper
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (t : ℝ) (ht : delay ≤ t) : (ℛ).input t (calendarChoice sourceQuery t) ≤ 10 := by
  have hh := trigger_background (calendarChoice_trigger sourceQuery t)
  have ht0 : 0 ≤ t := (by norm_num [delay,questionLength,epsilon] : (0 : ℝ) ≤ delay).trans ht
  rw [actual_inputRead s hs G hG use sourceQuery high ω hω t ht0]
  exact inputRead_after_delay_le_ten use sourceQuery high t ht _ _ hh.1.1 hh.2.2

end
end MindFormal.RetellingSeparation.Symmetric
