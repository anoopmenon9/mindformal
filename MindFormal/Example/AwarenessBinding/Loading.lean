import MindFormal.Equations.AdmittedMind
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
set_option linter.style.header false

/-! WE1's exact state-dependent diagonal loading. This untagged source
fragment does not assert admission, a native run, a box or a crossing chance.
-/
namespace MindFormal.AwarenessBinding
noncomputable section

abbrev Coord := CoordinateIndex (Fin 1) 1 Unit Unit

def epsilon : ℝ := 1 / 1000000

def row (z : ℝ) : ℝ := epsilon ^ 2 * (1 + Real.tanh z / 4)

theorem epsilon_pos : 0 < epsilon := by norm_num [epsilon]

theorem row_bounds (z : ℝ) :
    3 * epsilon ^ 2 / 4 < row z ∧ row z < 5 * epsilon ^ 2 / 4 := by
  have hp := sq_pos_of_pos epsilon_pos
  have h₁ := mul_lt_mul_of_pos_left (Real.neg_one_lt_tanh z) hp
  have h₂ := mul_lt_mul_of_pos_left (Real.tanh_lt_one z) hp
  constructor <;> dsimp [row] <;> nlinarith

theorem row_pos (z : ℝ) : 0 < row z :=
  (by norm_num [epsilon] : 0 < 3 * epsilon ^ 2 / 4).trans (row_bounds z).1

/-- Each nontrace coordinate uses its own original source. -/
def loading (s : MindState (Fin 1) 1 Unit Unit) (c j : Coord) : ℝ :=
  match c with
  | .inr (.inr (.inr _)) => 0
  | _ => if j = c then row (s c) else 0

theorem trace_loading (s : MindState (Fin 1) 1 Unit Unit) (j : Coord) :
    loading s (.inr (.inr (.inr (0, ())))) j = 0 := rfl

end
end MindFormal.AwarenessBinding
