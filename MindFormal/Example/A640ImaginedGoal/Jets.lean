import MindFormal.Example.A640ImaginedGoal.Field
import MindFormal.Run.A640ImaginedGoal.Matched
set_option linter.style.header false

/-! Exact MS5.3/MS5.4 evaluations of the complete original drift.
The one-sided input/mode values are supplied by the native records later.
No coefficient, writer or value coordinate is deleted in these evaluations. -/
namespace MindFormal.A640ImaginedGoal
noncomputable section
open Set
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def arm (k : Fin 2) : ℝ := if k = 0 then 1 else 3

theorem arm_bounds (k : Fin 2) : 0 < arm k ∧ arm k ≤ 3 := by
  fin_cases k <;> norm_num [arm]

def outputScore (s : State) (i : Fin 3) : ℝ :=
  mindActivity s i + (mindValue s i 0 () - mindValue s i 1 ()) / 10

def outputSlope (strength : ℝ) (s : State) : ℝ :=
  outputScore (field false strength (before false) (onlyPulse 0) s) 1

def residualSlope (strength : ℝ) (s : State) (b : Fin 2) : ℝ :=
  let f := field false strength (before false) (onlyPulse 0) s
  ∑ j : Fin 3, ((mindActivity f j - 2 * mindTrace f j ()) * mindValue s j b () +
    (mindActivity s j - 2 * mindTrace s j ()) * mindValue f j b ())

def gainSlope (strength : ℝ) (s : State) : ℝ :=
  (residualSlope strength s 0 + residualSlope strength s 1) /
    (1 + residual (before false) s 0 + residual (before false) s 1) ^ 2

theorem action_pools (h : ℝ) :
    pool 1 (support false 1 (before false) (onlyPulse 0) (initial false h)) = 37 / 10 ∧
    pool 1 (support false 3 (before false) (onlyPulse 0) (initial false h)) = 57 / 10 := by
  norm_num [pool, support, drive, salience, valueSize, prediction, onlyPulse,
    before, initial, mindActivity, mindTrace, mindRelation, mindValue, Fin.sum_univ_succ]

theorem action_targets (h : ℝ) :
    target false 1 (before false) (onlyPulse 0) (initial false h) 0 = 63 / 370 ∧
    target false 3 (before false) (onlyPulse 0) (initial false h) 0 = 81 / 190 ∧
    target false 1 (before false) (onlyPulse 0) (initial false h) 1 = 83 / 370 ∧
    target false 3 (before false) (onlyPulse 0) (initial false h) 1 = 21 / 190 := by
  norm_num [target, normalizedTarget, pool, support, drive, salience, valueSize,
    prediction, onlyPulse, before, initial, mindActivity, mindTrace, mindRelation,
    mindValue, Fin.sum_univ_succ]

theorem action_value_slopes (strength h : ℝ) :
    mindValue (field false strength (before false) (onlyPulse 0) (initial false h)) 1 0 ()
      = 3 / 40 ∧
    mindValue (field false strength (before false) (onlyPulse 0) (initial false h)) 1 1 ()
      = 9 / 80 := by
  norm_num [field, residual, before, initial, mindActivity, mindTrace, mindValue,
    Fin.sum_univ_succ]

theorem action_value_read_slope (strength h : ℝ) :
    (mindValue (field false strength (before false) (onlyPulse 0) (initial false h)) 1 0 () -
      mindValue (field false strength (before false) (onlyPulse 0) (initial false h)) 1 1 ()) /
      10 = -(3 / 800) := by
  rw [(action_value_slopes strength h).1, (action_value_slopes strength h).2]
  norm_num

theorem action_output_slopes (h : ℝ) :
    outputSlope 1 (initial false h) = 2089 / 29600 ∧
    outputSlope 3 (initial false h) = -(657 / 15200) := by
  dsimp only [outputSlope, outputScore]
  change (target false 1 (before false) (onlyPulse 0) (initial false h) 1 -
    3 / 20 + _) = _ ∧
    (target false 3 (before false) (onlyPulse 0) (initial false h) 1 - 3 / 20 + _) = _
  rw [(action_targets h).2.2.1, (action_targets h).2.2.2,
    action_value_read_slope, action_value_read_slope]
  norm_num

theorem action_goal_slopes (h : ℝ) :
    mindActivity (field false 1 (before false) (onlyPulse 0) (initial false h)) 0 = -(17 / 74) ∧
    mindActivity (field false 3 (before false) (onlyPulse 0) (initial false h)) 0 = 1 / 38 := by
  change target false 1 _ _ _ 0 - 2 / 5 = _ ∧ target false 3 _ _ _ 0 - 2 / 5 = _
  rw [(action_targets h).1, (action_targets h).2.1]
  norm_num

theorem action_gain_slope (strength h : ℝ) :
    gainSlope strength (initial false h) = -(11 / 140) := by
  norm_num [gainSlope, residualSlope, residual, field, before, initial,
    mindActivity, mindTrace, mindValue, Fin.sum_univ_succ]

theorem access_targets :
    target true 1 (after true) (onlyPulse 2) (initial true 0) 0 = 517 / 2330 ∧
    target true 3 (after true) (onlyPulse 2) (initial true 0) 0 = 139 / 1110 ∧
    target true 1 (after true) (onlyPulse 0) (initial true 0) 0 = 207 / 430 ∧
    target true 3 (after true) (onlyPulse 0) (initial true 0) 0 = 54 / 85 := by
  norm_num [target, normalizedTarget, pool, support, drive, salience, valueSize,
    prediction, onlyPulse, after, initial, mindActivity, mindTrace, mindRelation,
    mindValue, Fin.sum_univ_succ]

end
end MindFormal.A640ImaginedGoal
