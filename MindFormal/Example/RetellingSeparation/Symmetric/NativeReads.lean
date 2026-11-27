import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.DelayFocus
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.RetellingSeparation.Symmetric
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

def reportContent (i : Contents) : Prop :=
  i=acknowledgement ∨ i=original ∨ i=replacement ∨ i=highOne ∨
    i=lowOne ∨ i=highTwo ∨ i=lowTwo

theorem reportContent_background (i : Contents) (hi : reportContent i)
    (hd : i ≠ original) (hb : i ≠ replacement) : background i := by
  refine ⟨?_,hd,hb⟩
  rcases hi with rfl | h | h | rfl | rfl | rfl | rfl
  · norm_num [acknowledgement,event]
  · exact (hd h).elim
  · exact (hb h).elim
  · norm_num [highOne,event]
  · norm_num [lowOne,event]
  · norm_num [highTwo,event]
  · norm_num [lowTwo,event]

theorem reportContent_ne_cue (i : Contents) (hi : reportContent i) (b : Bool) :
    i ≠ questionCue b := by
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases b <;> norm_num [questionCue,acknowledgement,original,replacement,
      highOne,lowOne,highTwo,lowTwo,cue,source]

variable {Ω : Type*} [MeasurableSpace Ω]
variable (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
  (hG : CompletedEquationGround G) (use : Use) (sourceQuery high : Bool) (ω : Ω)
local notation "ℰ" => experiment s hs G hG use sourceQuery high preparation
local notation "ℛ" => StateExperiment.supportHistory ℰ ω

theorem action_score (t : ℝ) (i : Contents) :
    (ℛ).reads.scores false ((ℛ).realPath t) i=(ℛ).x t i := by
  change (mind s).reads.output (physicalReadState i ((ℛ).realPath t))=_
  exact output_read s _ i

theorem action_guard (t : ℝ) (i : Contents) :
    (ℛ).reads.guards false ((ℛ).realPath t) i=
      if reportContent i then (ℛ).x t i-1/1000 else -1 := by
  change (if (mind s).reads.outputs i then
    (mind s).reads.output (physicalReadState i ((ℛ).realPath t))-((1/1000 : ℚ) : ℝ)
    else -1)=_
  rw [output_read]
  simp [mind,RationalMind.toInstance,data,reportContent,or_assoc,
    PhysicalGlobalData.x,PhysicalGlobalData.state]

theorem qualified_report_content (t : ℝ) (i : Contents)
    (hq : 0 ≤ (ℛ).reads.guards false ((ℛ).realPath t) i) : reportContent i := by
  rw [action_guard] at hq
  by_contra hh
  rw [ite_eq_right hh] at hq
  norm_num at hq

/-- The same strict IV margins work in each short query and its washout.
Event value is controlled separately from every other moving value. -/
theorem focused_event_margin
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) horizon)
    (he : 23 / 50 - 4 * innovationAllowance ≤ (ℛ).x t event)
    (ho : ∀ i, i ≠ event → (ℛ).x t i ≤ 8 / 25 + 8 * innovationAllowance) :
    3/50 < (ℛ).reads.guards true ((ℛ).realPath t) event ∧
      ∀ i, i ≠ event → (ℛ).reads.scores true ((ℛ).realPath t) i+1/20 <
        (ℛ).reads.scores true ((ℛ).realPath t) event := by
  have hv := abs_le.mp (event_value_retention s hs G hG use sourceQuery high ω hω hb t ht)
  have hn : innovationAllowance < (1/100000 : ℝ) := by norm_num [innovationAllowance,epsilon]
  constructor
  · rw [focus_guard]
    exact lt_min (by linarith) (by linarith)
  · intro i hi
    rw [focus_score,focus_score]
    have hvi := abs_lt.mp (all_values_bound s hs G hG use sourceQuery high ω hω hb t ht i)
    linarith [ho i hi]

end
end MindFormal.RetellingSeparation.Symmetric
