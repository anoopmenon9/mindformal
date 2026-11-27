import MindFormal.Tools.A617Judgment.EpisodeNormalization
import MindFormal.Tools.A617Judgment.EpisodeResolvent
set_option linter.style.header false

/-! The computed average annihilates the full polynomial generator. -/
namespace MindFormal.A617Judgment.Episodes
noncomputable section
open Matrix Finset
open scoped BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
namespace Quadratic

omit [Nonempty I] in
/-- This is an invariant functional of the complete filtered generator,
not merely an average of its world-only block. -/
theorem average_neg_generator (G : Generator I) (d : I → ℝ)
    (hd : d ᵥ* G.Q = 0) {ν rate A : ℝ} (hν : 0 < ν) (hrate : 0 < rate)
    (p : Quadratic I) : average G d ν rate A (neg (generator G ν rate A p)) = 0 := by
  let h := neg (generator G ν rate A p)
  have hrr (i j : I) : rrSolve G rate h i j = p.rr i j := by
    apply G.rateSolution_unique (by linarith : 0 < 2*rate)
    intro s
    dsimp [h,neg,generator]
    ring
  have hrx (i j : I) : rxSolve G ν rate h i j = p.rx i j := by
    apply G.rateSolution_unique (add_pos hrate hν)
    intro s
    change (rate+ν)*p.rx i j s-(G.Q *ᵥ p.rx i j) s =
      h.rx i j s+rate*(rrSolve G rate h i j s+rrSolve G rate h j i s)
    rw [hrr i j,hrr j i]
    dsimp [h,neg,generator]
    ring
  have hxx (i j : I) : xxSolve G ν rate h i j = p.xx i j := by
    apply G.rateSolution_unique (by linarith : 0 < 2*ν)
    intro s
    rw [hrx i j]
    dsimp [h,neg,generator]
    ring
  have hr (i : I) : rSolve G ν rate A h i = p.r i := by
    apply G.rateSolution_unique hrate
    intro s
    rw [hrx i s]
    dsimp [h,neg,generator]
    ring
  have hx (i : I) : xSolve G ν rate A h i = p.x i := by
    apply G.rateSolution_unique hν
    intro s
    rw [hr i,hxx s i,hxx i s]
    dsimp [h,neg,generator]
    ring
  have hc : constantForce G ν rate A h = -(G.Q *ᵥ p.c) := by
    funext s
    dsimp only [constantForce]
    rw [hx s]
    dsimp [h,neg,generator]
    ring
  change Generator.mean d (constantForce G ν rate A h) = 0
  rw [hc]
  simp only [Generator.mean,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib]
  exact neg_eq_zero.mpr (G.mean_generator d p.c hd)

end Quadratic
end
end MindFormal.A617Judgment.Episodes
