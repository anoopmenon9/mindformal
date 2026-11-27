import MindFormal.Tools.A617Judgment.SupportAffineIdentity
set_option linter.style.header false

namespace MindFormal.A617Judgment.SupportLearning
noncomputable section
open Set
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem blank_relation_bound {β m X R K : ℝ}
    (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (hm : 0 ≤ m) (hX : 0 ≤ X) (hR : 0 ≤ R) (hK : 0 ≤ K)
    (x r : I → ℝ) (w : I → I → ℝ) (hx : ∀ i, |x i| ≤ X) (hr : ∀ i, |r i| ≤ R)
    (hw : ∀ i j, |w i j| ≤ K) (i j : I) :
    |relationWriter β m 0 x r w i j| ≤
      m*(((1-β)*(Fintype.card I)*K+β)*R*X+β*K*X) := by
  have hζ : 0 ≤ 1-β := sub_nonneg.mpr hβ1
  have hpred : |∑ k,w i k*x k| ≤ (Fintype.card I)*K*X := by
    calc
      _ ≤ ∑ k,|w i k| *|x k| := by
        simpa only [abs_mul] using Finset.abs_sum_le_sum_abs (fun k : I ↦ w i k*x k) Finset.univ
      _ ≤ ∑ _k : I,K*X := Finset.sum_le_sum fun k _ ↦
        mul_le_mul (hw i k) (hx k) (abs_nonneg _) hK
      _ = _ := by simp; ring
  have hfirst : |(1-β)*r j*((0 : I → ℝ) i-∑ k,w i k*x k)| ≤
      (1-β)*R*((Fintype.card I)*K*X) := by
    simp only [Pi.zero_apply,zero_sub,abs_mul,abs_neg,abs_of_nonneg hζ]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hr j) hζ) hpred
      (abs_nonneg _) (mul_nonneg hζ hR)
  have hsecond : |β*x i*(r j-w i j)| ≤ β*X*(R+K) := by
    rw [abs_mul,abs_mul,abs_of_nonneg hβ]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hx i) hβ)
      ((abs_sub _ _).trans (add_le_add (hr j) (hw i j))) (abs_nonneg _) (mul_nonneg hβ hX)
  rw [relationWriter_expanded,abs_mul,abs_of_nonneg hm]
  exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
    (add_le_add hfirst hsecond)) hm).trans_eq (by ring)

omit [DecidableEq I] in
theorem blank_value_bound {η lr τ X R V : ℝ}
    (hη : 0 ≤ η) (hlr : 0 ≤ lr) (hτ : 0 < τ) (hX : 0 ≤ X) (hR : 0 ≤ R) (_hV : 0 ≤ V)
    (x r : I → ℝ) (v : I → Fin 2 → ℝ) (hx : ∀ i, |x i| ≤ X) (hr : ∀ i, |r i| ≤ R)
    (hv : ∀ i b, |v i b| ≤ V) (i : I) (b : Fin 2) :
    |valueWriter η lr τ 0 x r v i b| ≤
      η*(Fintype.card I)*V*(lr*R*X+(lr+1/τ)*R^2) := by
  classical
  have hB : 0 ≤ lr+1/τ := by positivity
  have hc (j : I) : |valueCoefficient lr τ x r i j| ≤ lr*R*X+(lr+1/τ)*R^2 := by
    unfold valueCoefficient
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_nonneg hlr,abs_of_nonneg hB]
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left (hr i) hlr) (hx j)
      (abs_nonneg _) (mul_nonneg hlr hR)
    have h2 := mul_le_mul (mul_le_mul_of_nonneg_left (hr i) hB) (hr j)
      (abs_nonneg _) (mul_nonneg hB hR)
    nlinarith
  unfold valueWriter
  simp only [Pi.zero_apply,mul_zero,zero_add,abs_mul,abs_of_nonneg hη]
  have hs : |∑ j,valueCoefficient lr τ x r i j*v j b| ≤
      (Fintype.card I)*(lr*R*X+(lr+1/τ)*R^2)*V := by
    calc
      _ ≤ ∑ j,|valueCoefficient lr τ x r i j| *|v j b| := by
        simpa only [abs_mul] using Finset.abs_sum_le_sum_abs
          (fun j : I ↦ valueCoefficient lr τ x r i j*v j b) Finset.univ
      _ ≤ ∑ _j : I,(lr*R*X+(lr+1/τ)*R^2)*V := Finset.sum_le_sum fun j _ ↦
        mul_le_mul (hc j) (hv j b) (abs_nonneg _) (by positivity)
      _ = _ := by simp; ring
  exact (mul_le_mul_of_nonneg_left hs hη).trans_eq (by ring)

end
end MindFormal.A617Judgment.SupportLearning
