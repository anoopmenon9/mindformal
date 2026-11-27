import MindFormal.Chapters.Ch18.PatternJacobian
set_option linter.style.header false

namespace MindFormal.ReadPatterns
noncomputable section
open Set LoadRegions

/-- The comparison's four regions, obtained from logic_iff, calibration_iff,
first_zero_iff and nash_utility_iff. This is KM1.1's intersection input. -/
def comparisonRegions : Fin 4 → Set (Fin 3 → ℝ) :=
  ![{x | 0 ≤ logicResidual (x 0) (x 1)}, {x | probabilityResidual (x 1) = 0},
    {x | 0 ≤ utilityResidual (x 1) (x 2)}, {x | 0 ≤ utilityResidual (x 1) (x 2)}]

/-- The pool is calibrated for a positive probability bit and explicitly
off the calibration plane otherwise. -/
def pointPool (p : Bool) : ℝ := if p then 3 else 3001 / 1000

/-- Eight explicit comparison settings; units, meaning and payoffs do not
depend on the chosen bits. Only the three physical settings move. -/
def witness (l p u : Bool) : Fin 3 → ℝ :=
  ![rise 1 3 * (7 / (20 * pointPool p) - 1 / 10) +
      (if l then -rise 1 3 / 1000 else rise 1 3 / 1000),
    pointPool p,
    (4 - pointPool p) / 60 + (if u then 1 / 2000 else -1 / 2000)]

/-- Each of the eight explicit points lies in the same open neighbourhood,
so all target, floor and deadline checks apply to every witness. -/
theorem witness_neighbourhood (l p u : Bool) :
    neighbourhood (witness l p u 0) (witness l p u 1) (witness l p u 2) := by
  have hh := horizon_bounds
  cases l <;> cases p <;> cases u <;>
    norm_num [neighbourhood, witness, pointPool] <;> constructor <;> linarith

/-- Every chosen triple of bits is realized, with the Nash bit forced to
the utility bit by the already computed dominant-act game. -/
theorem witness_pattern (l p u : Bool) :
    pattern comparisonRegions (witness l p u) = ![l, p, u, u] := by
  have hh := horizon_bounds
  cases l <;> cases p <;> cases u <;> ext j <;> fin_cases j <;>
    norm_num [pattern, comparisonRegions, witness, pointPool,
      logicResidual, probabilityResidual, utilityResidual] <;> linarith

/-- Exactly eight patterns occur in the neighbourhood: a pattern occurs
if and only if its Nash and utility bits agree. -/
theorem patterns_exact (b : Fin 4 → Bool) :
    (∃ x : Fin 3 → ℝ, neighbourhood (x 0) (x 1) (x 2) ∧
      pattern comparisonRegions x = b) ↔ b 3 = b 2 := by
  constructor
  · rintro ⟨x, _, hb⟩
    rw [← hb]
    rfl
  · intro hb
    refine ⟨witness (b 0) (b 1) (b 2), witness_neighbourhood _ _ _, ?_⟩
    rw [witness_pattern]
    ext j
    fin_cases j <;>
      simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Fin.reduceFinMk, Matrix.cons_val]
    exact hb.symm

/-- KM1.4's literal list of eight labels, excluding exactly b_N ≠ b_U. -/
theorem listed_patterns : ∀ b : Fin 4 → Bool, b 3 = b 2 ↔
    b ∈ ({![false, false, false, false], ![false, false, true, true],
      ![false, true, false, false], ![false, true, true, true],
      ![true, false, false, false], ![true, false, true, true],
      ![true, true, false, false], ![true, true, true, true]} : Finset (Fin 4 → Bool)) := by
  decide

end
end MindFormal.ReadPatterns
