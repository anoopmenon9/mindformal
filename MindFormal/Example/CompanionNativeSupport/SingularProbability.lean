import MindFormal.Example.CompanionNativeSupport.SingularClocks
set_option linter.style.header false

namespace MindFormal.CompanionNativeSupport.SingularBoundary
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The actual first native V event through the inclusive unit horizon. -/
abbrev firstAction (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (m : ℝ) (hm : 0 ≤ m) (ω : Ω) : Option (ℝ × Fin 1) :=
  let R := (experiment G hG m hm).supportHistory ω
  ((R.native 1 false).search 0).event

/-- The exact finite native label probabilities at all four sum inputs:
an action occurs through one iff all three binary sources are present. -/
theorem native_sum_probability (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (m : Fin 4) :
    G.μ {ω | firstAction G hG (m : ℝ) (by positivity) ω ≠ none} =
      if m = 3 then 1 else 0 := by
  let := G.probability
  by_cases hm : m = 3
  · subst m
    rw [ite_eq_left rfl]
    change G.μ {ω | firstAction G hG 3 (by norm_num) ω ≠ none} = 1
    calc
      _ = G.μ Set.univ := measure_congr (by
        filter_upwards [full_first_action G hG] with ω hω
        change (firstAction G hG 3 (by norm_num) ω ≠ none) = True
        simp only [firstAction]
        rw [hω]
        simp)
      _ = 1 := measure_univ
  · rw [ite_eq_right hm]
    have hm2 : (m : ℝ) ≤ 2 := by
      have : m.val ≤ 2 := by omega
      exact_mod_cast this
    calc
      _ = G.μ ∅ := measure_congr (by
        filter_upwards [proper_silence G hG (m : ℝ) (by positivity) hm2] with ω hω
        change (firstAction G hG (m : ℝ) (by positivity) ω ≠ none) = False
        simp only [firstAction,hω 0,ne_eq,not_true_eq_false])
      _ = 0 := measure_empty

end
end MindFormal.CompanionNativeSupport.SingularBoundary
