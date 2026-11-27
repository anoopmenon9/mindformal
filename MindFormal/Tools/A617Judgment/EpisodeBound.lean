import MindFormal.Tools.A617Judgment.EpisodePolynomial
set_option linter.style.header false

/-! A finite, directly evaluable corrector bound on the baseline filter box. -/
namespace MindFormal.A617Judgment.Episodes
noncomputable section
open Finset
open scoped BigOperators
variable {I : Type*} [Fintype I]

namespace Quadratic

def localBound (p : Quadratic I) (A : ℝ) (s : I) : ℝ :=
  |p.c s| + (∑ i, |p.x i s| * A) + (∑ i, |p.r i s| * A) +
    (∑ i, ∑ j, |p.xx i j s| * A^2) +
    (∑ i, ∑ j, |p.rx i j s| * A^2) +
    (∑ i, ∑ j, |p.rr i j s| * A^2)

def bound (p : Quadratic I) (A : ℝ) : ℝ := ∑ s, localBound p A s

theorem linear_bound (a x : I → ℝ) {A : ℝ}
    (hx : ∀ i, |x i| ≤ A) : |∑ i, a i*x i| ≤ ∑ i, |a i| * A := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hx i) (abs_nonneg _)

theorem quadratic_bound (a : I → I → ℝ) (x y : I → ℝ) {A : ℝ}
    (hA : 0 ≤ A) (hx : ∀ i, |x i| ≤ A) (hy : ∀ i, |y i| ≤ A) :
    |∑ i, ∑ j, a i j*x i*y j| ≤ ∑ i, ∑ j, |a i j| * A^2 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul,abs_mul]
  calc
    |a i j| * |x i| * |y j| ≤ |a i j| * A*A :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hx i) (abs_nonneg _)) (hy j)
        (abs_nonneg _) (mul_nonneg (abs_nonneg _) hA)
    _ = _ := by ring

theorem localBound_nonneg (p : Quadratic I) {A : ℝ} (hA : 0 ≤ A) (s : I) :
    0 ≤ localBound p A s := by
  unfold localBound
  positivity

theorem eval_le_localBound (p : Quadratic I) {A : ℝ} (hA : 0 ≤ A)
    (s : I) (x r : I → ℝ) (hx : ∀ i, |x i| ≤ A) (hr : ∀ i, |r i| ≤ A) :
    |eval p s x r| ≤ localBound p A s := by
  have h1 := linear_bound (fun i ↦ p.x i s) x hx
  have h2 := linear_bound (fun i ↦ p.r i s) r hr
  have h3 := quadratic_bound (fun i j ↦ p.xx i j s) x x hA hx hx
  have h4 := quadratic_bound (fun i j ↦ p.rx i j s) r x hA hr hx
  have h5 := quadratic_bound (fun i j ↦ p.rr i j s) r r hA hr hr
  unfold eval localBound
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add
          ((abs_add_le _ _).trans (add_le_add le_rfl h1)) h2)) h3)) h4)) h5)

theorem bound_nonneg (p : Quadratic I) {A : ℝ} (hA : 0 ≤ A) :
    0 ≤ bound p A := Finset.sum_nonneg fun s _ ↦ localBound_nonneg p hA s

theorem eval_le_bound (p : Quadratic I) {A : ℝ} (hA : 0 ≤ A)
    (s : I) (x r : I → ℝ) (hx : ∀ i, |x i| ≤ A) (hr : ∀ i, |r i| ≤ A) :
    |eval p s x r| ≤ bound p A := by
  classical
  exact (eval_le_localBound p hA s x r hx hr).trans
    (Finset.single_le_sum (fun t _ ↦ localBound_nonneg p hA t) (Finset.mem_univ s))

/-- The world jump leaves the filters fixed; both endpoint evaluations pay
one copy of the same computed polynomial bound. -/
theorem jump_le (p : Quadratic I) {A : ℝ} (hA : 0 ≤ A)
    (s t : I) (x r : I → ℝ) (hx : ∀ i, |x i| ≤ A) (hr : ∀ i, |r i| ≤ A) :
    |eval p t x r-eval p s x r| ≤ 2*bound p A := by
  have hs := eval_le_bound p hA s x r hx hr
  have ht := eval_le_bound p hA t x r hx hr
  have hh := (abs_sub _ _).trans (add_le_add ht hs)
  linarith

end Quadratic
end
end MindFormal.A617Judgment.Episodes
