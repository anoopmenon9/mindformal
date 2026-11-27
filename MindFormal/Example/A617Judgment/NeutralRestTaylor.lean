import MindFormal.Example.A617Judgment.NeutralRestBranch
set_option linter.style.header false

namespace MindFormal.A617Judgment.NeutralRest
noncomputable section
open Set Matrix ShareTaylor
open scoped BigOperators
variable {N : ℕ} {σ g R M : ℝ} {W : Matrix (Fin N) (Fin N) ℝ}
    {u₀ E : Fin N → ℝ} (B : Branch σ g W u₀ E R)

theorem Branch.raw_distance (hσ : 0 < σ) (hM : 0 ≤ M)
    (hrow : ∀ i, ∑ j, |W i j| ≤ M) (hL : ((N : ℝ) + 1) / σ * M < 1)
    (y : ℝ) (hy : y ∈ Icc (-R) R) :
    ‖y • E+W.mulVecLin (B.state y-B.state 0)‖ ≤
      ‖E‖*|y|/(1-((N : ℝ)+1)/σ*M) := by
  let c := ((N : ℝ)+1)/σ
  let δ := B.state y-B.state 0
  let d := y • E+W.mulVecLin δ
  let D := ‖E‖*|y|+M*‖δ‖
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hd : ‖d‖ ≤ D := by
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs]
    dsimp only [D]
    nlinarith [matrix_bound hM W hrow δ]
  have hcoord (i : Fin N) : |B.support y i-B.support 0 i| ≤ D := by
    change |(B.support y-B.support 0) i| ≤ D
    rw [B.support_difference y hy]
    exact masked_bound hD B.rawMask d (fun j ↦
      (show |d j| ≤ ‖d‖ from by
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm d j).trans hd) i
  have hdist := branch_difference (g := g) hσ hD B.activeMask (B.support 0) (B.support y)
    (B.support_nonneg 0) (B.support_nonneg y) hcoord
  rw [← B.target_identity y hy,← B.target_identity 0 B.zero_mem] at hdist
  have hδ : ‖δ‖ ≤ c*‖E‖*|y|/(1-c*M) := by
    apply absorb hL
    change ‖δ‖ ≤ c*M*‖δ‖+c*‖E‖*|y|
    have hh : ((N : ℝ)+1)*D/σ=c*M*‖δ‖+c*‖E‖*|y| := by dsimp [D,c]; ring
    exact hdist.trans_eq hh
  have hden : 0 < 1-c*M := by linarith
  apply hd.trans
  calc
    D ≤ ‖E‖*|y|+M*(c*‖E‖*|y|/(1-c*M)) :=
      by
        dsimp only [D]
        linarith [mul_le_mul_of_nonneg_left hδ hM]
    _ = ‖E‖*|y|/(1-c*M) := by
      simpa only [mul_assoc] using feedback_fraction (‖E‖*|y|) c M hden.ne'

theorem Branch.quadratic_remainder (hσ : 0 < σ) (hM : 0 ≤ M)
    (hrow : ∀ i, ∑ j, |W i j| ≤ M) (hL : ((N : ℝ) + 1) / σ * M < 1)
    (y : ℝ) (hy : y ∈ Icc (-R) R) :
    ‖B.state y-B.state 0-y • B.tangent‖ ≤
      (N : ℝ)*((N : ℝ)+1)*‖E‖^2*y^2/(σ^2*(1-((N : ℝ)+1)/σ*M)^3) := by
  let c := ((N : ℝ)+1)/σ
  let L := branchLinear σ B.activeMask B.rawMask (B.support 0)
  let δ := B.state y-B.state 0
  let d := y • E+W.mulVecLin δ
  let D := ‖E‖*|y|/(1-c*M)
  have hden : 0 < 1-c*M := by linarith
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hd : ‖d‖ ≤ D := B.raw_distance hσ hM hrow hL y hy
  have hr := branch_remainder (g := g) hσ hD B.activeMask B.rawMask (B.support 0) (B.support y) d
    (B.support_nonneg 0) (B.support_nonneg y)
    (fun i ↦ (show |d i| ≤ ‖d‖ from by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm d i).trans hd)
    (B.support_difference y hy)
  rw [← B.target_identity y hy,← B.target_identity 0 B.zero_mem] at hr
  have hB (v : Fin N → ℝ) : ‖L v‖ ≤ c*‖v‖ := by
    exact (branchLinear_bound hσ (norm_nonneg v) B.activeMask B.rawMask (B.support 0) v
      (B.support_nonneg 0) (fun i ↦ by
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm v i)).trans_eq
          (by dsimp [c]; ring)
  have hh := implicit_remainder L W.mulVecLin (by positivity) hL hB
    (matrix_bound hM W hrow) E B.tangent δ (B.tangent_equation hσ)
    (show ‖δ-L (y • E+W.mulVecLin δ)‖ ≤
        ((N : ℝ)*((N : ℝ)+1)/σ^2)*(‖E‖*|y|/(1-c*M))^2 by
      exact hr.trans_eq (by dsimp [D]; ring))
  exact hh.trans_eq (by rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_div])

end
end MindFormal.A617Judgment.NeutralRest
