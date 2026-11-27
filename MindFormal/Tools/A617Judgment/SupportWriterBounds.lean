import MindFormal.Tools.A617Judgment.EpisodeRowBounds
import MindFormal.Tools.A617Judgment.SupportPrimitives
set_option linter.style.header false

namespace MindFormal.A617Judgment.SupportLearning
noncomputable section
open Set Matrix Episodes
open scoped BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem sum_mul_abs_bound (a z : I → ℝ) {K : ℝ} (hz : ∀ i, |z i| ≤ K) :
    |∑ i,a i*z i| ≤ (∑ i,|a i|)*K := by
  classical
  calc
    _ ≤ ∑ i,|a i*z i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i,|a i| * K := Finset.sum_le_sum fun i _ ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hz i) (abs_nonneg _)
    _ = _ := (Finset.sum_mul _ _ _).symm

def relationWriter (β m : ℝ) (u x r : I → ℝ) (w : I → I → ℝ) (i j : I) : ℝ :=
  m*(instantForce β u x r i j-∑ k,instantMatrix β x r i j k*w i k)

theorem relationWriter_distance {β m X A δ dw du Ub K : ℝ}
    (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (hm : 0 ≤ m) (hX : 0 ≤ X)
    (hδ : 0 ≤ δ) (hdw : 0 ≤ dw) (_hdu : 0 ≤ du) (hUb : 0 ≤ Ub) (hK : 0 ≤ K)
    (u ub x r xb rb : I → ℝ) (w v : I → I → ℝ)
    (hx : ∀ i, |x i| ≤ X) (hr : ∀ i, |r i| ≤ X)
    (hxb : ∀ i, |xb i| ≤ A)
    (hxd : ∀ i, |x i - xb i| ≤ δ) (hrd : ∀ i, |r i - rb i| ≤ δ)
    (hwd : ∀ i j, |w i j - v i j| ≤ dw) (hv : ∀ i j, |v i j| ≤ K)
    (hud : ∀ i, |u i - ub i| ≤ du) (hub : ∀ i, |ub i| ≤ Ub) (i j : I) :
    |relationWriter β m u x r w i j-relationWriter β m ub xb rb v i j| ≤
      m*((1-β)*X*du+((Fintype.card I)*(1-β)*X^2+β*X)*dw+
        ((1-β)*Ub+β*(X+A))*δ+
        (((Fintype.card I)*(1-β)*(X+A)+β)*δ)*K) := by
  have hζ : 0 ≤ 1-β := sub_nonneg.mpr hβ1
  let a := instantForce β u x r i j-instantForce β ub x r i j
  let b := instantForce β ub x r i j-instantForce β ub xb rb i j
  let c := ∑ k,instantMatrix β x r i j k*(w i k-v i k)
  let e := ∑ k,(instantMatrix β x r i j k-instantMatrix β xb rb i j k)*v i k
  have ha : |a| ≤ (1-β)*X*du := by
    have heq : a=(1-β)*r j*(u i-ub i) := by dsimp [a,instantForce]; ring
    rw [heq,abs_mul,abs_mul,abs_of_nonneg hζ]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hr j) hζ) (hud i)
      (abs_nonneg _) (mul_nonneg hζ hX)
  have hb : |b| ≤ ((1-β)*Ub+β*(X+A))*δ :=
    instantForce_distance hβ hβ1 hUb hX hδ ub x r xb rb i j (hub i) (hr j) (hxb i)
      (hxd i) (hrd j)
  have hc : |c| ≤ ((Fintype.card I)*(1-β)*X^2+β*X)*dw :=
    (sum_mul_abs_bound _ _ (hwd i)).trans (mul_le_mul_of_nonneg_right
      (instantMatrix_row_bound hβ hβ1 hX x r hx hr i j) hdw)
  have he : |e| ≤ (((Fintype.card I)*(1-β)*(X+A)+β)*δ)*K :=
    (sum_mul_abs_bound _ _ (hv i)).trans (mul_le_mul_of_nonneg_right
      (instantMatrix_row_distance hβ hβ1 hX hδ x r xb rb hxb hxd hr hrd i j) hK)
  have hid : relationWriter β m u x r w i j-relationWriter β m ub xb rb v i j=
      m*(a+b-c-e) := by
    dsimp [relationWriter,a,b,c,e]
    simp only [Finset.sum_sub_distrib,sub_mul,mul_sub]
    ring
  rw [hid,abs_mul,abs_of_nonneg hm]
  apply mul_le_mul_of_nonneg_left _ hm
  have hh : |a+b-c-e| ≤ |a|+|b|+|c|+|e| :=
    (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
      (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
  linarith

def valueCoefficient (rate τ : ℝ) (x r : I → ℝ) (i j : I) : ℝ :=
  rate*r i*x j-(rate+1/τ)*r i*r j

def valueWriter (η rate τ : ℝ) (reward : Fin 2 → ℝ) (x r : I → ℝ)
    (v : I → Fin 2 → ℝ) (i : I) (b : Fin 2) : ℝ :=
  η*(r i*reward b+∑ j,valueCoefficient rate τ x r i j*v j b)

omit [DecidableEq I] [Fintype I] in
theorem valueCoefficient_bound {rate τ X : ℝ} (hrate : 0 ≤ rate) (hτ : 0 < τ)
    (hX : 0 ≤ X) (x r : I → ℝ) (hx : ∀ i, |x i| ≤ X)
    (hr : ∀ i, |r i| ≤ X) (i j : I) :
    |valueCoefficient rate τ x r i j| ≤ (2*rate+1/τ)*X^2 := by
  classical
  have hp : 0 ≤ rate+1/τ := by positivity
  have h1 := mul_le_mul (hr i) (hx j) (abs_nonneg _) hX
  have h2 := mul_le_mul (hr i) (hr j) (abs_nonneg _) hX
  have he := abs_sub (rate*r i*x j) ((rate+1/τ)*r i*r j)
  simp only [abs_mul,abs_of_nonneg hrate,abs_of_nonneg hp] at he
  unfold valueCoefficient
  nlinarith [mul_le_mul_of_nonneg_left h1 hrate,mul_le_mul_of_nonneg_left h2 hp]

omit [DecidableEq I] [Fintype I] in
theorem valueCoefficient_distance {rate τ X A δ : ℝ} (hrate : 0 ≤ rate)
    (hτ : 0 < τ) (hX : 0 ≤ X) (hδ : 0 ≤ δ)
    (x r xb rb : I → ℝ) (hr : ∀ i, |r i| ≤ X)
    (hxb : ∀ i, |xb i| ≤ A) (hrb : ∀ i, |rb i| ≤ A)
    (hxd : ∀ i, |x i - xb i| ≤ δ) (hrd : ∀ i, |r i - rb i| ≤ δ) (i j : I) :
    |valueCoefficient rate τ x r i j-valueCoefficient rate τ xb rb i j| ≤
      (2*rate+1/τ)*(X+A)*δ := by
  classical
  have hp : 0 ≤ rate+1/τ := by positivity
  have h1 := product_distance (hr i) (hxb j) (hrd i) (hxd j) hX hδ
  have h2 := product_distance (hr i) (hrb j) (hrd i) (hrd j) hX hδ
  have hid : valueCoefficient rate τ x r i j-valueCoefficient rate τ xb rb i j=
      rate*(r i*x j-rb i*xb j)-(rate+1/τ)*(r i*r j-rb i*rb j) := by
    unfold valueCoefficient; ring
  rw [hid]
  have he := abs_sub (rate*(r i*x j-rb i*xb j)) ((rate+1/τ)*(r i*r j-rb i*rb j))
  simp only [abs_mul,abs_of_nonneg hrate,abs_of_nonneg hp] at he
  nlinarith [mul_le_mul_of_nonneg_left h1 hrate,mul_le_mul_of_nonneg_left h2 hp]

end
end MindFormal.A617Judgment.SupportLearning
