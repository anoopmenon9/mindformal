import MindFormal.Tools.A641Awareness.TransferLogic
import MindFormal.Tools.A630GameLearning.Sampling

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A695GamesRoles
noncomputable section
open Set MeasureTheory ProbabilityTheory

theorem normalized_increment {a b d e : ℝ} (hd : d ≠ 0) (he : e ≠ 0) :
    b/e-a/d = (b-a-(a/d)*(e-d))/e := by field_simp; ring

def tailIncrement (numerator denominator : ℕ → ℝ) (j : ℕ) : ℝ :=
  (numerator (j+1)-numerator j-
    (numerator j/denominator j)*(denominator (j+1)-denominator j))/denominator (j+1)

theorem first_fourth_tail (numerator denominator : ℕ → ℝ)
    (hd : ∀ j ≤ 3, 0 < denominator j) :
    numerator 3/denominator 3-numerator 0/denominator 0 =
      tailIncrement numerator denominator 0 + tailIncrement numerator denominator 1 +
        tailIncrement numerator denominator 2 := by
  have hi (j : ℕ) (hj : j < 3) := normalized_increment
    (a := numerator j) (b := numerator (j+1))
    (ne_of_gt (hd j (by omega))) (ne_of_gt (hd (j+1) (by omega)))
  have h0 := hi 0 (by norm_num)
  have h1 := hi 1 (by norm_num)
  have h2 := hi 2 (by norm_num)
  dsimp only [tailIncrement]
  norm_num only [Nat.reduceAdd] at h0 h1 h2 ⊢
  linarith

theorem tail_order_iff (numerator denominator : ℕ → ℝ)
    (hd : ∀ j ≤ 3, 0 < denominator j) :
    numerator 0/denominator 0 ≤ numerator 3/denominator 3 ↔
      0 ≤ tailIncrement numerator denominator 0 + tailIncrement numerator denominator 1 +
        tailIncrement numerator denominator 2 := by
  rw [← first_fourth_tail numerator denominator hd]
  exact sub_nonneg.symm

/-- No temporal independence is used: the two medians are on one ground. -/
theorem median_decrease_probability {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (first fourth : Ω → ℝ) (cut : ℝ) :
    max 0 (μ.real {ω | fourth ω ≤ cut}-μ.real {ω | first ω ≤ cut}) ≤
      μ.real {ω | fourth ω < first ω} := by
  apply max_le measureReal_nonneg
  have hi : {ω | fourth ω ≤ cut} ⊆
      {ω | first ω ≤ cut} ∪ {ω | fourth ω < first ω} := by
    intro ω hω
    by_cases h : first ω ≤ cut
    · exact Or.inl h
    · exact Or.inr (lt_of_le_of_lt hω (lt_of_not_ge h))
  have hm := (measureReal_mono (μ := μ) hi).trans (measureReal_union_le _ _)
  linarith

theorem strict_median_margins {p0 p3 q0 q3 e0 e3 : ℝ}
    (h0 : |p0-q0| ≤ e0) (h3 : |p3-q3| ≤ e3)
    (low : q0 < 1/2-e0) (high : 1/2+e3 < q3) :
    p0 < 1/2 ∧ 1/2 < p3 := by
  constructor <;> linarith [(abs_le.mp h0).1,(abs_le.mp h0).2,
    (abs_le.mp h3).1,(abs_le.mp h3).2]

end
end MindFormal.A695GamesRoles
