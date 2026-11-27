import MindFormal.Tools.A617Judgment.EpisodeBound
set_option linter.style.header false

/-! Normalization of the complete polynomial corrector, rather than only
its world-only coefficient. The average functional is computed by the same
finite inverse as the Poisson solve. -/
namespace MindFormal.A617Judgment.Episodes
noncomputable section
open Matrix Finset
open scoped BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
namespace Quadratic

omit [DecidableEq I] [Nonempty I] in
theorem eval_neg (h : Quadratic I) (s : I) (x r : I → ℝ) :
    eval (neg h) s x r = -eval h s x r := by
  simp only [eval,neg,neg_mul,Finset.sum_neg_distrib]
  ring

omit [DecidableEq I] [Nonempty I] in
theorem eval_center (h : Quadratic I) (a : ℝ) (s : I) (x r : I → ℝ) :
    eval (center h a) s x r = eval h s x r-a := by
  dsimp [eval,center]
  ring

omit [Nonempty I] in
theorem average_center (G : Generator I) (d : I → ℝ) (hds : ∑ i, d i = 1)
    (ν rate A a : ℝ) (h : Quadratic I) :
    average G d ν rate A (center h a) = average G d ν rate A h-a := by
  have he : constantForce G ν rate A (center h a) =
      fun s ↦ constantForce G ν rate A h s-a := by
    funext s
    change h.c s-a+ν*A*xSolve G ν rate A h s s =
      h.c s+ν*A*xSolve G ν rate A h s s-a
    ring
  unfold average
  rw [he]
  simp only [Generator.mean,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hds,one_mul]

omit [Nonempty I] in
theorem generator_center (G : Generator I) (ν rate A a : ℝ) (h : Quadratic I) :
    generator G ν rate A (center h a) = generator G ν rate A h := by
  ext
  · rename_i s
    change (G.Q *ᵥ (fun t ↦ h.c t-a)) s + _ = (G.Q *ᵥ h.c) s + _
    congr 1
    simp only [Matrix.mulVec,dotProduct,mul_sub,Finset.sum_sub_distrib,
      ← Finset.sum_mul,G.row_zero,zero_mul,sub_zero]
  all_goals rfl

def normalizedSolution (G : Generator I) (d : I → ℝ) (ν rate A : ℝ)
    (h : Quadratic I) : Quadratic I :=
  center (solution G d ν rate A h) (average G d ν rate A (solution G d ν rate A h))

omit [Nonempty I] in
theorem normalizedSolution_average (G : Generator I) (d : I → ℝ)
    (hds : ∑ i, d i = 1) (ν rate A : ℝ) (h : Quadratic I) :
    average G d ν rate A (normalizedSolution G d ν rate A h) = 0 := by
  rw [normalizedSolution,average_center G d hds,sub_self]

/-- Evaluation of the derived coefficient equation on arbitrary filter
coordinates; no acquisition event or response bound is supplied. -/
theorem normalizedSolution_spec (G : Generator I) (hir : G.Irreducible) (d : I → ℝ)
    (hd : d ᵥ* G.Q = 0) (hds : ∑ i, d i = 1) {ν rate A : ℝ}
    (hν : 0 < ν) (hrate : 0 < rate) (h : Quadratic I) (s : I) (x r : I → ℝ) :
    -eval (generator G ν rate A (normalizedSolution G d ν rate A h)) s x r =
      eval h s x r-average G d ν rate A h := by
  have hh := congrArg (fun p : Quadratic I ↦ eval p s x r)
    (solution_spec G hir d hd hds (A := A) hν hrate h)
  rw [eval_neg,eval_center] at hh
  simpa only [normalizedSolution,generator_center] using hh

end Quadratic
end
end MindFormal.A617Judgment.Episodes
