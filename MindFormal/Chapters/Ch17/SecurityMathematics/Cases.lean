import MindFormal.Chapters.Ch17.SecurityMathematics.Applications
import MindFormal.Chapters.Ch17.SecurityMathematics.Limits
set_option linter.style.header false

namespace MindFormal.Security
noncomputable section

/-- Q=4 enumerates five candidates and contains the exact intended
quarter mixture. This is an exact table calculation, without a claim
that the native noisy controller realizes an exact quarter forever. -/
theorem grid_four_case : Fintype.card (Grid 1 4) = 5 ∧
    ∃ g : Grid 1 4, gridMixture g = rowMixture (1/4) ∧
      worst quarterTable (gridMixture g) = value quarterTable := by
  constructor
  · rw [grid_card]
    norm_num
  · let g : Grid 1 4 := ⟨![1,3],by simp [Fin.sum_univ_two]⟩
    have he : gridMixture g = rowMixture (1/4) := by
      funext i
      fin_cases i <;> norm_num [gridMixture,g,rowMixture]
    exact ⟨g,he,he ▸ security_sacrifices_upside.1⟩

/-- A private product choice attains the bound against every opponent
distribution. Correlation within an opponent profile needs no model. -/
theorem quarter_private_case (q : Fin 2 → ℝ) (hq : FiniteDecision.Probability q) :
    (3/4 : ℝ) ≤ payment quarterTable (rowMixture (1/4)) q := by
  rw [← quarter_value]
  apply (protects_iff quarterTable _ _).mpr _ q hq
  exact security_sacrifices_upside.1.ge

end
end MindFormal.Security
