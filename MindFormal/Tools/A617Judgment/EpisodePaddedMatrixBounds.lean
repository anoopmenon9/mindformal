import MindFormal.Tools.A617Judgment.EpisodePadding
set_option linter.style.header false
namespace MindFormal.A617Judgment.Episodes
noncomputable section
open Matrix
open scoped BigOperators
variable {N : ℕ}

theorem padMatrix_nonneg (G : Matrix (Fin N) (Fin N) ℝ) (hG : ∀ i j, 0 ≤ G i j)
    (i j : Fin (N + 1)) : 0 ≤ padMatrix G i j := by
  refine Fin.lastCases ?_ (fun i ↦ ?_) i
  · simp [padMatrix]
  · refine Fin.lastCases ?_ (fun j ↦ ?_) j
    · simp [padMatrix,padVector]
    · simpa [padMatrix,padVector] using hG i j

theorem padMatrix_row_bound {M : ℝ} (hM : 0 ≤ M)
    (G : Matrix (Fin N) (Fin N) ℝ) (hrow : ∀ i, ∑ j, |G i j| ≤ M)
    (i : Fin (N + 1)) : ∑ j, |padMatrix G i j| ≤ M := by
  refine Fin.lastCases ?_ (fun i ↦ ?_) i
  · simpa [padMatrix] using hM
  · simpa [padMatrix,padVector,Fin.sum_univ_castSucc] using hrow i

end
end MindFormal.A617Judgment.Episodes
