import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.PostDelayObservations
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.RetellingSeparation.Symmetric
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

def triggerStart (i : Contents) : ℝ :=
  if i = cue ∨ i = source then delay else if i = promptOne then 200-questionLength else
    300-questionLength

def triggerStop (i : Contents) : ℝ :=
  if i = cue ∨ i = source then 100+questionLength else if i = promptOne then 200+questionLength
    else 300+questionLength

theorem inputRead_trigger_off (use : Use) (b high : Bool) (t : ℝ)
    (h : FiniteActionHistory Contents) (i : Contents) (hi : trigger i)
    (hw : t < triggerStart i ∨ triggerStop i ≤ t) : inputRead use b high t h i = 0 := by
  have hibg := trigger_background hi
  have ho := ordinaryInput_background use t i hibg.1
  by_cases hout : 0 ≤ t ∧ t ≤ horizon ∧ (t = 0 ∨ RetainedClock.nextIndex h ≠ 0)
  · rw [inputRead,ite_eq_left hout,ite_eq_right hibg.1.1,ite_eq_right hibg.2.2,ho]
    simp only [ite_self,zero_add]
    rcases hi with rfl | rfl | rfl | rfl <;> cases b <;>
      norm_num [questionCue,cue,source,event,primary,promptOne,promptTwo] <;>
      rcases hw with hw | hw <;>
      norm_num [triggerStart,triggerStop,cue,source,promptOne,promptTwo] at hw <;>
      (intros; linarith)
  · simp [inputRead,hout]

variable {Ω : Type*} [MeasurableSpace Ω]
variable (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
  (hG : CompletedEquationGround G) (use : Use) (sourceQuery high : Bool) (ω : Ω)
local notation "ℰ" => experiment s hs G hG use sourceQuery high preparation
local notation "ℛ" => StateExperiment.supportHistory ℰ ω

theorem actual_trigger_off_input
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (t : ℝ) (ht : 0 ≤ t) (i : Contents) (hi : trigger i)
    (hw : t < triggerStart i ∨ triggerStop i ≤ t) : (ℛ).input t i = 0 := by
  rw [actual_inputRead s hs G hG use sourceQuery high ω hω t ht]
  exact inputRead_trigger_off use sourceQuery high t _ i hi hw

/-- A nonmotor background row with no external input has strictly negative
raw input, including during a different question and after a causal return. -/
theorem nonmotor_zero_target
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) horizon)
    (hq : ∀ i, (ℛ).pulse t i = if i = event then 1 else 0)
    (i : Contents) (hi : background i) (hm : ¬ratingMotor i)
    (hu : (ℛ).input t i = 0) (hw : (ℛ).W t i cue ≤ 1 / 500) : (ℛ).target i t = 0 := by
  have hp := background_prediction_envelope s hs G hG use sourceQuery high ω hb t ht i hw
  rw [initial_inactive_nonmotor ((ℛ).x t) i hi hm] at hp
  have hx := (activity_cap s hs G hG use sourceQuery high ω hb t ht cue).2
  have hraw : actualRaw s hs G hG use sourceQuery high ω t i ≤ 0 := by
    unfold actualRaw
    rw [hu,hq i,ite_eq_right hi.1]
    simp only [drive,zero_add,zero_mul,zero_sub]
    have hn : 10^5*epsilon < (1/1000 : ℝ) := by norm_num [epsilon]
    linarith
  exact zero_target_of_raw_nonpos s hs G hG use sourceQuery high ω t i hraw

end
end MindFormal.RetellingSeparation.Symmetric
