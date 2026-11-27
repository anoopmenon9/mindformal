import MindFormal.Tools.A617Judgment.EpisodeRowComparison
set_option linter.style.header false

/-! Bounds for the complete neutral structural writer, including its
self entry and every reverse entry. -/
namespace MindFormal.A617Judgment.Episodes
noncomputable section
open Matrix Finset
open scoped BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]

def instantMatrix (β : ℝ) (x r : I → ℝ) (i : I) : Matrix I I ℝ :=
  fun j k ↦ (1-β)*r j*x k+if j=k then β*x i else 0

def instantForce (β : ℝ) (u x r : I → ℝ) (i : I) : I → ℝ :=
  fun j ↦ r j*((1-β)*u i+β*x i)

theorem product_distance {a b c d X A δ : ℝ}
    (ha : |a| ≤ X) (hd : |d| ≤ A) (had : |a - c| ≤ δ) (hbd : |b - d| ≤ δ)
    (hX : 0 ≤ X) (hδ : 0 ≤ δ) : |a*b - c*d| ≤ (X+A)*δ := by
  rw [show a*b-c*d=a*(b-d)+(a-c)*d by ring]
  calc
    _ ≤ |a*(b-d)|+|(a-c)*d| := abs_add_le _ _
    _ = |a| *|b - d|+|a - c| *|d| := by rw [abs_mul,abs_mul]
    _ ≤ X*δ+δ*A := add_le_add
      (mul_le_mul ha hbd (abs_nonneg _) hX)
      (mul_le_mul had hd (abs_nonneg _) hδ)
    _ = _ := by ring

omit [Fintype I] [DecidableEq I] in
theorem instantForce_distance {β U X A δ : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1)
    (hU : 0 ≤ U) (hX : 0 ≤ X) (hδ : 0 ≤ δ)
    (u x r y s : I → ℝ) (i j : I)
    (hu : |u i| ≤ U) (hr : |r j| ≤ X) (hy : |y i| ≤ A)
    (hxδ : |x i - y i| ≤ δ) (hrδ : |r j - s j| ≤ δ) :
    |instantForce β u x r i j-instantForce β u y s i j| ≤
      ((1-β)*U+β*(X+A))*δ := by
  have hz : 0 ≤ 1-β := sub_nonneg.mpr hβ1
  have hp := product_distance hr hy hrδ hxδ hX hδ
  change |r j*((1-β)*u i+β*x i)-s j*((1-β)*u i+β*y i)| ≤ _
  rw [show r j*((1-β)*u i+β*x i)-s j*((1-β)*u i+β*y i) =
    ((1-β)*u i)*(r j-s j)+β*(r j*x i-s j*y i) by ring]
  calc
    _ ≤ |((1-β)*u i)*(r j-s j)|+|β*(r j*x i-s j*y i)| := abs_add_le _ _
    _ = (1-β)*|u i| *|r j - s j|+β*|r j*x i-s j*y i| := by
      rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg hz,abs_of_nonneg hβ]
    _ ≤ (1-β)*U*δ+β*((X+A)*δ) := add_le_add
      (mul_le_mul (mul_le_mul_of_nonneg_left hu hz) hrδ (abs_nonneg _)
        (mul_nonneg hz hU)) (mul_le_mul_of_nonneg_left hp hβ)
    _ = _ := by ring

theorem instantMatrix_row_bound {β X : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (hX : 0 ≤ X)
    (x r : I → ℝ) (hx : ∀ i, |x i| ≤ X) (hr : ∀ j, |r j| ≤ X) (i j : I) :
    (∑ k, |instantMatrix β x r i j k|) ≤
      (Fintype.card I : ℝ)*(1-β)*X^2+β*X := by
  have hz : 0 ≤ 1-β := sub_nonneg.mpr hβ1
  have hb (k : I) : |instantMatrix β x r i j k| ≤
      (1-β)*X^2+if j=k then β*X else 0 := by
    unfold instantMatrix
    apply (abs_add_le _ _).trans
    apply add_le_add
    · rw [abs_mul,abs_mul,abs_of_nonneg hz]
      have hh := mul_le_mul (hr j) (hx k) (abs_nonneg _) hX
      nlinarith [mul_le_mul_of_nonneg_left hh hz]
    · split_ifs
      · rw [abs_mul,abs_of_nonneg hβ]
        exact mul_le_mul_of_nonneg_left (hx i) hβ
      · simp
  calc
    _ ≤ ∑ k, ((1-β)*X^2+if j=k then β*X else 0) := sum_le_sum fun k _ ↦ hb k
    _ = _ := by simp [sum_add_distrib];ring

theorem instantMatrix_row_distance {β X A δ : ℝ}
    (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (hX : 0 ≤ X) (hδ : 0 ≤ δ)
    (x r y s : I → ℝ) (hy : ∀ i, |y i| ≤ A)
    (hxδ : ∀ i, |x i - y i| ≤ δ) (hr : ∀ i, |r i| ≤ X)
    (hrδ : ∀ i, |r i - s i| ≤ δ) (i j : I) :
    (∑ k, |instantMatrix β x r i j k-instantMatrix β y s i j k|) ≤
      ((Fintype.card I : ℝ)*(1-β)*(X+A)+β)*δ := by
  have hz : 0 ≤ 1-β := sub_nonneg.mpr hβ1
  have hb (k : I) :
      |instantMatrix β x r i j k-instantMatrix β y s i j k| ≤
        (1-β)*((X+A)*δ)+if j=k then β*δ else 0 := by
    have hp := product_distance (hr j) (hy k) (hrδ j) (hxδ k) hX hδ
    unfold instantMatrix
    by_cases hjk : j=k
    · simp only [ite_eq_left hjk]
      rw [show (1-β)*r j*x k+β*x i-((1-β)*s j*y k+β*y i)=
        (1-β)*(r j*x k-s j*y k)+β*(x i-y i) by ring]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul,abs_of_nonneg hz,abs_of_nonneg hβ]
      exact add_le_add (mul_le_mul_of_nonneg_left hp hz)
        (mul_le_mul_of_nonneg_left (hxδ i) hβ)
    · simp only [ite_eq_right hjk,add_zero]
      rw [show (1-β)*r j*x k-(1-β)*s j*y k=(1-β)*(r j*x k-s j*y k) by ring,
        abs_mul,abs_of_nonneg hz]
      exact mul_le_mul_of_nonneg_left hp hz
  calc
    _ ≤ ∑ k, ((1-β)*((X+A)*δ)+if j=k then β*δ else 0) := sum_le_sum fun k _ ↦ hb k
    _ = _ := by simp [sum_add_distrib];ring

end
end MindFormal.A617Judgment.Episodes
