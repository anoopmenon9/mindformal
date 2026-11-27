import MindFormal.Example.A617Judgment.NeutralRestTaylor
set_option linter.style.header false

namespace MindFormal.A617Judgment.NeutralRest
noncomputable section
open Set Matrix
open scoped BigOperators
variable {N : ℕ}

def read (l : Fin N → ℝ) (c : ℝ) (x : Fin N → ℝ) : ℝ := ∑ i, l i*x i+c
def readWeight (l : Fin N → ℝ) : ℝ := ∑ i, |l i|

theorem readWeight_nonneg (l : Fin N → ℝ) : 0 ≤ readWeight l :=
  Finset.sum_nonneg (fun i _ ↦ abs_nonneg (l i))

theorem linear_bound (l x : Fin N → ℝ) {d : ℝ} (hx : ∀ i, |x i| ≤ d) :
    |∑ i, l i*x i| ≤ readWeight l*d := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [readWeight,Finset.sum_mul]
  exact Finset.sum_le_sum (fun i _ ↦ by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hx i) (abs_nonneg _))

theorem read_difference (l : Fin N → ℝ) (c : ℝ) (x z : Fin N → ℝ)
    {d : ℝ} (hx : ∀ i, |x i - z i| ≤ d) :
    |read l c x-read l c z| ≤ readWeight l*d := by
  have hi : read l c x-read l c z=∑ i, l i*(x i-z i) := by
    simp only [read,mul_sub,Finset.sum_sub_distrib]
    ring
  rw [hi]
  exact linear_bound l (x-z) hx

variable {σ g R M : ℝ} {W : Matrix (Fin N) (Fin N) ℝ}
    {u₀ E : Fin N → ℝ} (B : Branch σ g W u₀ E R)

def curvature (l : Fin N → ℝ) (σ M : ℝ) (E : Fin N → ℝ) : ℝ :=
  2*readWeight l*N*(N+1)*‖E‖^2/(σ^2*(1-((N : ℝ)+1)/σ*M)^3)

theorem Branch.read_remainder (hσ : 0 < σ) (hM : 0 ≤ M)
    (hrow : ∀ i, ∑ j, |W i j| ≤ M) (hL : ((N : ℝ) + 1) / σ * M < 1)
    (l : Fin N → ℝ) (c y : ℝ) (hy : y ∈ Icc (-R) R) :
    |read l c (B.state y)-read l c (B.state 0)-(∑ i, l i*B.tangent i)*y| ≤
      curvature l σ M E/2*y^2 := by
  let v := B.state y-B.state 0-y • B.tangent
  have h := linear_bound l v (d := ‖v‖) (fun i ↦ by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm v i)
  have hi : read l c (B.state y)-read l c (B.state 0)-(∑ i, l i*B.tangent i)*y=
      ∑ i, l i*v i := by
    simp only [read,v,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sub,
      Finset.sum_sub_distrib,Finset.sum_mul]
    have hs : (∑ i, l i*B.tangent i*y)=∑ i, l i*(y*B.tangent i) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hs]
    ring
  rw [hi]
  apply h.trans
  apply (mul_le_mul_of_nonneg_left (B.quadratic_remainder hσ hM hrow hL y hy)
    (readWeight_nonneg l)).trans_eq
  dsimp only [curvature]
  ring

theorem Branch.sufficient_budget (hσ : 0 < σ) (hM : 0 ≤ M)
    (hrow : ∀ i, ∑ j, |W i j| ≤ M) (hL : ((N : ℝ) + 1) / σ * M < 1)
    (l : Fin N → ℝ) (c μ K ε d : ℝ)
    (hbudget : |read l c (B.state 0) - μ| + |(∑ i, l i * B.tangent i) - K| * R +
      curvature l σ M E / 2 * R ^ 2 + readWeight l * d ≤ ε)
    (y : ℝ) (hy : y ∈ Icc (-R) R) (x : Fin N → ℝ)
    (hx : ∀ i, |x i - B.state y i| ≤ d) :
    |read l c x-(μ+K*y)| ≤ ε := by
  have hden : 0 < 1-((N : ℝ)+1)/σ*M := by linarith
  have hH : 0 ≤ curvature l σ M E/2 := by
    have hw := readWeight_nonneg l
    unfold curvature
    positivity
  have hR : 0 ≤ R := B.radius_pos.le
  have habs : |y| ≤ R := abs_le.mpr hy
  have hsq : y^2 ≤ R^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr habs) (add_nonneg hR (abs_nonneg y)),sq_abs y]
  have hr := B.read_remainder hσ hM hrow hL l c y hy
  have hact := read_difference l c x (B.state y) hx
  have hlin : |((∑ i, l i*B.tangent i)-K)*y| ≤
      |(∑ i, l i*B.tangent i)-K| *R := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left habs (abs_nonneg _)
  have hid : read l c x-(μ+K*y)=
      (read l c x-read l c (B.state y))+
      (read l c (B.state y)-read l c (B.state 0)-(∑ i, l i*B.tangent i)*y)+
      (read l c (B.state 0)-μ)+((∑ i, l i*B.tangent i)-K)*y := by ring
  rw [hid]
  have ht := (abs_add_le ((read l c x-read l c (B.state y))+
      (read l c (B.state y)-read l c (B.state 0)-(∑ i, l i*B.tangent i)*y)+
      (read l c (B.state 0)-μ)) (((∑ i, l i*B.tangent i)-K)*y))
  have ht' := abs_add_le ((read l c x-read l c (B.state y))+
      (read l c (B.state y)-read l c (B.state 0)-(∑ i, l i*B.tangent i)*y))
      (read l c (B.state 0)-μ)
  have ht'' := abs_add_le (read l c x-read l c (B.state y))
      (read l c (B.state y)-read l c (B.state 0)-(∑ i, l i*B.tangent i)*y)
  nlinarith [mul_le_mul_of_nonneg_left hsq hH]

end
end MindFormal.A617Judgment.NeutralRest
