import MindFormal.Tools.A617Judgment.SupportWriterBounds
set_option linter.style.header false

namespace MindFormal.A617Judgment.SupportLearning
noncomputable section
open Set
open scoped BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem valueWriter_distance {η rate τ X A δ dw V Y0 : ℝ}
    (hη : 0 ≤ η) (hrate : 0 ≤ rate) (hτ : 0 < τ) (hX : 0 ≤ X)
    (hδ : 0 ≤ δ) (hdw : 0 ≤ dw) (hV : 0 ≤ V) (_hY0 : 0 ≤ Y0)
    (reward : Fin 2 → ℝ) (hreward : ∀ b, |reward b| ≤ Y0)
    (x r xb rb : I → ℝ) (v vb : I → Fin 2 → ℝ)
    (hx : ∀ i, |x i| ≤ X) (hr : ∀ i, |r i| ≤ X)
    (hxb : ∀ i, |xb i| ≤ A) (hrb : ∀ i, |rb i| ≤ A)
    (hxd : ∀ i, |x i - xb i| ≤ δ) (hrd : ∀ i, |r i - rb i| ≤ δ)
    (hvd : ∀ i b, |v i b - vb i b| ≤ dw) (hvb : ∀ i b, |vb i b| ≤ V)
    (i : I) (b : Fin 2) :
    |valueWriter η rate τ reward x r v i b-valueWriter η rate τ reward xb rb vb i b| ≤
      η*((Fintype.card I)*(2*rate+1/τ)*X^2*dw+
        (Y0+(Fintype.card I)*(2*rate+1/τ)*(X+A)*V)*δ) := by
  classical
  let a := (r i-rb i)*reward b
  let c := ∑ j,valueCoefficient rate τ x r i j*(v j b-vb j b)
  let e := ∑ j,(valueCoefficient rate τ x r i j-valueCoefficient rate τ xb rb i j)*vb j b
  have ha : |a| ≤ δ*Y0 := by
    rw [abs_mul]
    exact mul_le_mul (hrd i) (hreward b) (abs_nonneg _) hδ
  have hc : |c| ≤ (Fintype.card I)*((2*rate+1/τ)*X^2)*dw := by
    apply (sum_mul_abs_bound _ _ (fun j ↦ hvd j b)).trans
    apply mul_le_mul_of_nonneg_right _ hdw
    calc
      _ ≤ ∑ _j : I,(2*rate+1/τ)*X^2 := Finset.sum_le_sum fun j _ ↦
        valueCoefficient_bound hrate hτ hX x r hx hr i j
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have he : |e| ≤ (Fintype.card I)*((2*rate+1/τ)*(X+A)*δ)*V := by
    apply (sum_mul_abs_bound _ _ (fun j ↦ hvb j b)).trans
    apply mul_le_mul_of_nonneg_right _ hV
    calc
      _ ≤ ∑ _j : I,(2*rate+1/τ)*(X+A)*δ := Finset.sum_le_sum fun j _ ↦
        valueCoefficient_distance hrate hτ hX hδ x r xb rb hr hxb hrb hxd hrd i j
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hid : valueWriter η rate τ reward x r v i b-valueWriter η rate τ reward xb rb vb i b=
      η*(a+c+e) := by
    dsimp [valueWriter,a,c,e]
    simp only [Finset.sum_sub_distrib,mul_sub,sub_mul]
    ring
  rw [hid,abs_mul,abs_of_nonneg hη]
  apply mul_le_mul_of_nonneg_left _ hη
  have hh : |a+c+e| ≤ |a|+|c|+|e| :=
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  nlinarith

end
end MindFormal.A617Judgment.SupportLearning
