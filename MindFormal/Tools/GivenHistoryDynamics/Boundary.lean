import Mathlib
set_option linter.style.header false

namespace MindFormal.GivenHistoryDynamics

/-- An omitted additive normal push must actually be zero. -/
theorem omitted_push_iff {y start drift push noise : ℝ}
    (native : y = start + drift + push + noise) :
    y = start + drift + noise ↔ push = 0 := by
  constructor <;> intro h <;> linarith

/-- A cap rules out any claimed displacement above the available width. -/
theorem cap_obstructs_growth {x₀ xt cap gain : ℝ}
    (bounded : xt ≤ cap) (margin : cap - x₀ < gain) : ¬ gain ≤ xt - x₀ := by
  intro h
  linarith

/-- A floor rules out a claimed decrease above the available width. -/
theorem floor_obstructs_decrease {x₀ xt floor loss : ℝ}
    (bounded : floor ≤ xt) (margin : x₀ - floor < loss) : ¬ loss ≤ x₀ - xt := by
  intro h
  linarith

/-- A positive value floor can sustain a qualifying affine score. -/
theorem floor_obstructs_exclusion {x v floor weight bar : ℝ}
    (bounded : floor ≤ v) (sign : 0 ≤ weight) (margin : bar < x + weight * floor) :
    ¬ x + weight * v ≤ bar := by
  intro h
  nlinarith [mul_le_mul_of_nonneg_left bounded sign]

/-- An activity cap below the required activity level prevents the hit. -/
theorem cap_obstructs_answer {x value cap bar : ℝ}
    (bounded : x ≤ cap) (margin : cap + value < bar) : x + value < bar := by
  linarith

end MindFormal.GivenHistoryDynamics
