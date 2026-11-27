import MindFormal.Tools.A617Judgment.SupportBlankWriterBounds
set_option linter.style.header false

namespace MindFormal.A617Judgment.SupportLearning
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem query_relation_bound {β m X K E : ℝ}
    (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (hm : 0 ≤ m) (hX : 0 ≤ X) (_hK : 0 ≤ K) (_hE : 0 ≤ E)
    (u x r : I → ℝ) (w : I → I → ℝ) (hu : ∀ i, |u i| ≤ E)
    (hx : ∀ i, |x i| ≤ X) (hr : ∀ i, |r i| ≤ X) (hw : ∀ i j, |w i j| ≤ K) (i j : I) :
    |relationWriter β m u x r w i j| ≤
      m*(X*((1-β)*E+β*X)+((Fintype.card I)*(1-β)*X^2+β*X)*K) := by
  have hζ : 0 ≤ 1-β := sub_nonneg.mpr hβ1
  have hpred : |∑ k,w i k*x k| ≤ (Fintype.card I)*K*X := by
    have hb := sum_mul_abs_bound (fun k ↦ w i k) x hx
    have hs : (∑ k,|w i k|) ≤ (Fintype.card I)*K := by
      simpa using Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) ↦ hw i k)
    exact hb.trans (mul_le_mul_of_nonneg_right hs hX)
  have hfirst : |(1-β)*r j*(u i-∑ k,w i k*x k)| ≤
      (1-β)*X*(E+(Fintype.card I)*K*X) := by
    rw [abs_mul,abs_mul,abs_of_nonneg hζ]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hr j) hζ)
      ((abs_sub _ _).trans (add_le_add (hu i) hpred)) (abs_nonneg _) (mul_nonneg hζ hX)
  have hsecond : |β*x i*(r j-w i j)| ≤ β*X*(X+K) := by
    rw [abs_mul,abs_mul,abs_of_nonneg hβ]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hx i) hβ)
      ((abs_sub _ _).trans (add_le_add (hr j) (hw i j))) (abs_nonneg _) (mul_nonneg hβ hX)
  rw [relationWriter_expanded,abs_mul,abs_of_nonneg hm]
  exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
    (add_le_add hfirst hsecond)) hm).trans_eq (by ring)

end
end MindFormal.A617Judgment.SupportLearning
