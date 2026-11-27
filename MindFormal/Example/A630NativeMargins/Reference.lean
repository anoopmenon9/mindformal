import MindFormal.Example.A630NativeMargins.Construction
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.Calculus.Taylor

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630NativeMargins.Learning
noncomputable section
open Set MeasureTheory
open scoped NNReal Topology BigOperators

/-- The noiseless continuation retains the complete learning drift and
native rules of the admitted positive-noise family. -/
def reference {γ : ℝ} (hγ : 0 < γ) (negative : Bool) : PhysicalGlobalData 1 1 Unit Unit where
  data := (mind γ 1).drift
  regular := canonicalPresence_regular_of_primitives _
    (admission hγ (by norm_num : (0 : ℝ) < 1)).regular
    (admission hγ (by norm_num : (0 : ℝ) < 1)).presence_derivative_lipschitz
  rate_nonneg := fun l ↦ (admission hγ (by norm_num : (0 : ℝ) < 1)).rate_positive l |>.le
  start := start negative
  driver := 0
  driver_zero := rfl
  driver_trace := fun _ _ _ ↦ rfl
  read := fun _ _ _ ↦ input negative
  measurable := fun _ _ ↦ measurable_const
  nonnegative := fun _ _ _ _ ↦ by
    intro i
    cases negative <;> norm_num [input]
  bounded := fun _ _ _ _ ↦ ⟨1, by norm_num, fun _ _ ↦ by
    cases negative <;> norm_num [input]⟩
  pause := (mind γ 1).pause
  pause_pos := (admission hγ (by norm_num : (0 : ℝ) < 1)).pause_positive
  reads := (mind γ 1).reads

theorem reference_start {γ : ℝ} (hγ : 0 < γ) (negative : Bool) :
    (reference hγ negative).state 0 = (start negative).val :=
  physicalGlobal_state_zero _

theorem reference_input {γ : ℝ} (hγ : 0 < γ) (negative : Bool) (t : ℝ) :
    (reference hγ negative).input t = fun _ ↦ input negative := rfl

theorem reference_focus {γ : ℝ} (hγ : 0 < γ) (negative : Bool) (t : ℝ) :
    (reference hγ negative).pulse t = 0 := by
  let D := reference hγ negative
  have hn (k : ℕ) : ((D.native t true).search k).event = none := by
    cases he : ((D.native t true).search k).event with
    | none => rfl
    | some p =>
      have ha := ((D.native t true).search k).attained p.1 p.2 he |>.2.2
      change 0 ≤ min (mindActivity (D.realPath p.1).val p.2 - 1/8) (0-1) at ha
      have hb := (le_min_iff.mp ha).2
      norm_num at hb
  funext i
  change nativeFocusPulse (D.native t true) t i = 0
  simp [nativeFocusPulse, hn]

abbrev State := MindState (Fin 1) 1 Unit Unit

def raw (negative : Bool) (s : State) : ℝ :=
  input negative + mindRelation s 0 0 * mindActivity s 0 + mindTrace s 0 ()

def smoothField (γ : ℝ) (negative : Bool) (s : State) : State :=
  fun c ↦ match c with
  | .inl _ => γ / 2 * (mindTrace s 0 () * (input negative - mindRelation s 0 0 * mindActivity s 0) +
      mindActivity s 0 * (mindTrace s 0 () - mindRelation s 0 0))
  | .inr (.inl _) => raw negative s / (1 + raw negative s) - 1/4 - mindActivity s 0
  | .inr (.inr (.inl _)) => mindTrace s 0 () *
      (input negative + (mindActivity s 0 - 2 * mindTrace s 0 ()) * mindValue s 0 0 ())
  | .inr (.inr (.inr _)) => mindActivity s 0 - mindTrace s 0 ()

theorem initial_raw (negative : Bool) : raw negative (start negative).val = 1 := by
  cases negative <;> norm_num [raw, input, start, mindRelation, mindActivity, mindTrace]

theorem initial_smoothField (γ : ℝ) (negative : Bool) :
    smoothField γ negative (start negative).val = fun c ↦ match c with
      | .inl _ => if negative then -γ/16 else γ/8
      | .inr (.inl _) => 0
      | .inr (.inr (.inl _)) => input negative / 4
      | .inr (.inr (.inr _)) => 0 := by
  funext c
  rcases c with _ | (_ | (_ | _)) <;>
    cases negative <;>
    norm_num [smoothField, raw, input, start, mindRelation, mindActivity,
      mindTrace, mindValue] <;> ring

end
end MindFormal.A630NativeMargins.Learning
