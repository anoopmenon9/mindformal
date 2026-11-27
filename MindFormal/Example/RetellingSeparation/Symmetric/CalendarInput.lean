import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.Calendar
import MindFormal.Example.RetellingSeparation.Symmetric.QuestionInput
import MindFormal.Example.RetellingSeparation.Symmetric.BackgroundRaw
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.RetellingSeparation.Symmetric
noncomputable section
open Set MeasureTheory RetainedClock
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

theorem window_prompt_upper (a b t : ℝ) (P Q : Prop) :
    (if a ≤ t ∧ t < b ∧ P then (if Q then (10 : ℝ) else 0) else 0) ≤
      10*closedWindow a b t := by
  by_cases h : a ≤ t ∧ t < b ∧ P
  · have hw : t ∈ Icc a b := ⟨h.1,h.2.1.le⟩
    simp only [ite_eq_left h,closedWindow,indicator_of_mem hw]
    split_ifs <;> norm_num
  · rw [ite_eq_right h]
    positivity [closedWindow_nonnegative a b t]

theorem inputRead_background_calendar (use : Use) (sourceQuery high : Bool)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) horizon) (h : FiniteActionHistory Contents)
    (i : Contents) (hi : background i) :
    inputRead use sourceQuery high t h i ≤
      (level high+t/100)/10^6+10*calendarPulse t := by
  have hl : 0 < level high := by cases high <;> norm_num [level]
  have hK : 0 ≤ (level high+t/100)/10^6 := by positivity [ht.1]
  by_cases hout : 0 ≤ t ∧ t ≤ horizon ∧ (t = 0 ∨ nextIndex h ≠ 0)
  · have ho : (if t < delay then ordinaryInput use t i else 0) = 0 := by
      simp [ordinaryInput_background use t i hi]
    have hp : (if i = primary then (level high+t/100)/10^6 else 0) ≤
        (level high+t/100)/10^6 := by split_ifs <;> linarith
    have hq := window_prompt_upper delay (100+questionLength) t
      (nextIndex h = 1) (i = questionCue sourceQuery)
    have h1 := window_prompt_upper (200-questionLength) (200+questionLength) t
      (nextIndex h = 2) (i = promptOne)
    have h2 := window_prompt_upper (300-questionLength) (300+questionLength) t
      (nextIndex h = 3) (i = promptTwo)
    rw [inputRead,ite_eq_left hout,ite_eq_right hi.1,ho]
    unfold calendarPulse
    have hh := add_le_add (add_le_add (add_le_add hp hq) h1) h2
    convert hh using 1 <;> ring
  · rw [inputRead,ite_eq_right hout]
    exact add_nonneg hK (mul_nonneg (by norm_num) (calendarPulse_nonnegative t))

theorem calendarPulse_zero_or_one (t : ℝ) : calendarPulse t = 0 ∨ 1 ≤ calendarPulse t := by
  unfold calendarPulse closedWindow
  simp only [Set.indicator]
  split_ifs <;> norm_num

variable {Ω : Type*} [MeasurableSpace Ω]
variable (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
  (hG : CompletedEquationGround G) (use : Use) (sourceQuery high : Bool) (ω : Ω)
local notation "ℰ" => experiment s hs G hG use sourceQuery high preparation
local notation "ℛ" => StateExperiment.supportHistory ℰ ω

theorem background_drive_calendar
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) horizon)
    (hq : ∀ i, (ℛ).pulse t i = if i = event then 1 else 0)
    (i : Contents) (hi : background i) :
    (ℛ).data.drive ((ℛ).input t i) ((ℛ).pulse t i) (mindValue ((ℛ).state t) i) ≤
      1/180000+11*calendarPulse t := by
  have hu := inputRead_background_calendar use sourceQuery high t ht
    (actionPast t (((ℛ).toFinite t.toNNReal).coupledHistory false).val) i hi
  rw [← actual_inputRead s hs G hG use sourceQuery high ω hω t ht.1] at hu
  have hd := (drive_bounds ((ℛ).input_nonneg t i) (by norm_num : (0 : ℝ) ≤ 0)
    (mindValue ((ℛ).state t) i)).2
  have hl : level high ≤ 2 := by cases high <;> norm_num [level]
  have ht301 : t ≤ 301 := ht.2
  change drive _ _ _ ≤ _
  rw [hq i,ite_eq_right hi.1]
  linarith

end
end MindFormal.RetellingSeparation.Symmetric
