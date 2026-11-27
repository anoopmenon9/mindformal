import MindFormal.Tools.A617Judgment.SupportPolynomials

set_option linter.style.header false

namespace MindFormal.A617Choice.Training.Marked
noncomputable section
open Finset Matrix A617Judgment.Episodes
open scoped BigOperators
variable {I K : Type*} [Fintype I] [Fintype K] [DecidableEq I]

/-- Several outcome marks may have the same offered cue. Their filters add
at that cue; the native content set is not enlarged by outcome marks. -/
def project (cue : K → I) (x : K → ℝ) (i : I) : ℝ :=
  ∑ a, if cue a = i then x a else 0

theorem sum_project (cue : K → I) (f : I → ℝ) (x : K → ℝ) :
    (∑ i, f i * project cue x i) = ∑ a, f (cue a) * x a := by
  simp only [project, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp [mul_ite]

theorem sum_project_two (cue : K → I) (f : I → I → ℝ) (x y : K → ℝ) :
    (∑ i, ∑ j, f i j * project cue x i * project cue y j) =
      ∑ a, ∑ b, f (cue a) (cue b) * x a * y b := by
  calc
    _ = ∑ i, ∑ b, f i (cue b) * project cue x i * y b := by
      apply Finset.sum_congr rfl
      intro i _
      exact sum_project cue (fun j ↦ f i j * project cue x i) y
    _ = ∑ b, ∑ i, (f i (cue b) * y b) * project cue x i := by
      rw [Finset.sum_comm]
      congr 1
      funext b
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = ∑ b, ∑ a, (f (cue a) (cue b) * y b) * x a := by
      simp_rw [sum_project]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      ring

/-- Pull the actual polynomial coefficient arrays back to cue/outcome
marks. In particular a random delivery is retained as a mark coefficient. -/
def pull (cue : K → I) (p : Quadratic I) : Quadratic K where
  c s := p.c (cue s)
  x a s := p.x (cue a) (cue s)
  r a s := p.r (cue a) (cue s)
  xx a b s := p.xx (cue a) (cue b) (cue s)
  rx a b s := p.rx (cue a) (cue b) (cue s)
  rr a b s := p.rr (cue a) (cue b) (cue s)

theorem eval_pull (cue : K → I) (p : Quadratic I) (s : K) (x r : K → ℝ) :
    (pull cue p).eval s x r = p.eval (cue s) (project cue x) (project cue r) := by
  simp only [Quadratic.eval, pull, sum_project_two]
  simp only [sum_project]

end
end MindFormal.A617Choice.Training.Marked
