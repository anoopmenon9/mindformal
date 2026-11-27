import MindFormal.Tools.A617Judgment.SupportSlowBounds
set_option linter.style.header false

namespace MindFormal.A617Judgment.SupportLearning
noncomputable section
open Set Matrix Episodes
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem relationWriter_expanded (β m : ℝ) (u x r : I → ℝ) (w : I → I → ℝ) (i j : I) :
    relationWriter β m u x r w i j=
      m*((1-β)*r j*(u i-∑ k,w i k*x k)+β*x i*(r j-w i j)) := by
  have hsum : (∑ k,instantMatrix β x r i j k*w i k)=
      (1-β)*r j*(∑ k,w i k*x k)+β*x i*w i j := by
    simp only [instantMatrix,add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,
      Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  simp only [relationWriter,instantForce,hsum]
  ring

namespace SlowParameters
variable {d : ℕ} (P : SlowParameters)

theorem coefficient_value (s : Fin d) (x r : Fin d → ℝ) (y : Slow d → ℝ)
    (i : TrainingPort d) (b : Fin 2) :
    (P.instantaneousCoefficient s x r *ᵥ y) (.inr (i,b))=
      -P.η*(∑ j,valueCoefficient P.rate P.τ (expand x) (expand r) i j*y (.inr (j,b))) := by
  simp? [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Fintype.sum_prod_type,
    instantaneousCoefficient,coefficient,Quadratic.eval_add,Quadratic.eval_smul,
    eval_RXpoly,eval_RRpoly,ite_mul]
  simp only [Finset.mul_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  unfold valueCoefficient
  ring

/-- The polynomial block is the actual affine-branch system, including
the signed D4 contribution in III. -/
theorem affineWriter_identity (reward : Fin 2 → Fin d → ℝ)
    (s : Fin d) (x r : Fin d → ℝ) (y : Slow d → ℝ) :
    P.affineWriter (fun b ↦ reward b s) (fun i ↦ P.U*requested s i)
      (expand x) (expand r) y=
      P.instantaneousForce reward s x r-P.instantaneousCoefficient s x r *ᵥ y := by
  funext c
  rcases c with ⟨i,j⟩|⟨i,b⟩
  · simp only [affineWriter,Pi.sub_apply,P.force_relation reward s x r i j,
      P.coefficient_relation s x r y i j,relationWriter_expanded]
    ring
  · rw [Pi.sub_apply,P.coefficient_value]
    simp only [affineWriter,instantaneousForce,force,Quadratic.eval_smul,eval_RSpoly,
      valueWriter]
    ring

end SlowParameters
end
end MindFormal.A617Judgment.SupportLearning
