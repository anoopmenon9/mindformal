import MindFormal.Example.A695LearningValue.FormationBattery
import MindFormal.Example.A695LearningValue.FormationGain

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Formation
noncomputable section
open Set MeasureTheory AccessibleOutcome
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def readTime : Fin 5 → ℝ := ![3,4,5,6,6]

def test (a : Fin 5) (s : State) : ℝ :=
  ![margin (input 3) s 2,-margin (input 4) s 2,-margin (input 5) s 2,
    margin (input 6) s 0,margin (input 6) s 1] a

theorem test_continuous (a : Fin 5) : Continuous (test a) := by
  fin_cases a
  · exact margin_continuous _ _
  · exact (margin_continuous _ _).neg
  · exact (margin_continuous _ _).neg
  · exact margin_continuous _ _
  · exact margin_continuous _ _

theorem test_positive (a : Fin 5) : 0 < test a (state true (readTime a)) := by
  have h := passing_reference
  fin_cases a
  · simpa [test,readTime] using h.1
  · simpa [test,readTime] using neg_pos.mpr h.2.1
  · simpa [test,readTime] using neg_pos.mpr h.2.2.1
  · simpa [test,readTime] using h.2.2.2.1
  · simpa [test,readTime] using h.2.2.2.2

theorem passing_radius : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/10 ∧
    ∀ a y, ‖y-state true (readTime a)‖ ≤ δ → 0 < test a y :=
  finite_positive_radius test (fun a ↦ state true (readTime a))
    test_continuous test_positive (by norm_num)

def liveTest (a : Fin 3) (s : State) : ℝ :=
  ![mindValue s 3 0 ()-1/20,mindValue s 3 1 ()-1/10,gain (input 1) s-3/2] a

theorem liveTest_continuous (a : Fin 3) : Continuous (liveTest a) := by
  fin_cases a
  · change Continuous (fun s : State ↦ mindValue s 3 0 ()-1/20)
    unfold mindValue
    fun_prop
  · change Continuous (fun s : State ↦ mindValue s 3 1 ()-1/10)
    unfold mindValue
    fun_prop
  · exact (gain_continuous _).sub continuous_const

theorem liveTest_positive (pass : Bool) (a : Fin 3) :
    0 < liveTest a (state pass 1) := by
  fin_cases a
  · norm_num [liveTest,value_one]
  · norm_num [liveTest,value_one]
  · exact sub_pos.mpr (reference_gain_moves pass).2

theorem live_radius (pass : Bool) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/10 ∧
    ∀ a y, ‖y-state pass 1‖ ≤ δ → 0 < liveTest a y :=
  finite_positive_radius liveTest (fun _ ↦ state pass 1) liveTest_continuous
    (liveTest_positive pass) (by norm_num)

def recurrence (m : ℕ) : ℝ := 8*(m : ℝ)+3

theorem failing_radius (K : ℕ) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/10 ∧
    ∀ (a : Fin K) y, ‖y-state false (recurrence a)‖ ≤ δ →
      margin (input (recurrence a)) y 2 < 0 := by
  obtain ⟨δ,hd,hsmall,hall⟩ := finite_positive_radius
    (fun a : Fin K ↦ fun s : State ↦ -margin (input (recurrence a)) s 2)
    (fun a ↦ state false (recurrence a))
    (fun a ↦ (margin_continuous _ _).neg)
    (fun a ↦ neg_pos.mpr (failing_reference (by
      unfold recurrence
      positivity))) (by norm_num : (0 : ℝ)<1/10)
  exact ⟨δ,hd,hsmall,fun a y hy ↦ neg_pos.mp (hall a y hy)⟩

theorem recurring_joint (m : ℕ) :
    input (recurrence m) 0=1/10 ∧ input (recurrence m) 1=1/10 := by
  have he : (8*(m : ℝ)+3)/8=(m : ℝ)+(3/8 : ℝ) := by ring
  have hp : phase (recurrence m)=3 := by
    unfold phase recurrence
    rw [he,Int.floor_natCast_add]
    norm_num
  norm_num [input,slot,hp]

end
end MindFormal.A695LearningValue.Formation
