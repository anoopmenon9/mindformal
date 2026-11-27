import MindFormal.Tools.A617Judgment.EpisodeDynkinPath
import MindFormal.Tools.A617Judgment.EpisodeNormalization
set_option linter.style.header false

/-! The finite Poisson solve gives an exact occupation identity on the
constructed paths. The process below is defined from the actual path;
its martingale property is a separate proof obligation. -/
namespace MindFormal.A617Judgment.Episodes
noncomputable section
open Matrix MeasureTheory Filter Set
open scoped Topology BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]
namespace Quadratic

def dynkin (p : Quadratic I) (G : Generator I) (ν rate A : ℝ)
    (world : ℝ → I) (initial : I) (t : ℝ) : ℝ :=
  path p ν rate A world (world t) t - path p ν rate A world initial 0 -
    ∫ s in 0..t, path (generator G ν rate A p) ν rate A world (world s) s

omit [DecidableEq I] in
theorem path_bound (p : Quadratic I) {ν rate A t : ℝ}
    (hν : 0 < ν) (hrate : 0 < rate) (hA : 0 ≤ A) (ht : 0 ≤ t)
    (world : ℝ → I) (hm : ∀ i, MeasurableSet {t | world t = i}) (s : I) :
    |path p ν rate A world s t| ≤ bound p A := by
  apply eval_le_bound p hA s
  · intro i
    exact abs_le.mpr ⟨by linarith [(baselineX_bounds hν hA ht world hm i).1],
      (baselineX_bounds hν hA ht world hm i).2⟩
  · intro i
    exact abs_le.mpr ⟨by linarith [(baselineR_bounds hν hrate hA ht world hm i).1],
      (baselineR_bounds hν hrate hA ht world hm i).2⟩

theorem generator_path (G : Generator I) (p : Quadratic I) (ν rate A : ℝ)
    (world : ℝ → I) (t : ℝ) :
    path (generator G ν rate A p) ν rate A world (world t) t =
      (∑ j, G.Q (world t) j * path p ν rate A world j t) +
      velocity p ν rate A world (world t) t := by
  classical
  simpa only [path,velocity,portSignal,eq_comm] using
    eval_generator G ν rate A p (world t)
      (fun i ↦ baselineX ν A world i t) (fun i ↦ baselineR ν rate A world i t)

variable [Nonempty I]

/-- The source-centered integral is an endpoint term plus the explicitly
defined Dynkin process. This is an exact pathwise algebraic identity. -/
theorem occupation_identity (G : Generator I) (hir : G.Irreducible) (d : I → ℝ)
    (hd : d ᵥ* G.Q = 0) (hds : ∑ i, d i = 1) {ν rate A : ℝ}
    (hν : 0 < ν) (hrate : 0 < rate) (h : Quadratic I)
    (world : ℝ → I) (initial : I) (t : ℝ) :
    (∫ s in 0..t, path h ν rate A world (world s) s-average G d ν rate A h) =
      path (normalizedSolution G d ν rate A h) ν rate A world initial 0 -
      path (normalizedSolution G d ν rate A h) ν rate A world (world t) t +
      dynkin (normalizedSolution G d ν rate A h) G ν rate A world initial t := by
  have he : (∫ s in 0..t, path h ν rate A world (world s) s-average G d ν rate A h) =
      -(∫ s in 0..t, path (generator G ν rate A (normalizedSolution G d ν rate A h))
        ν rate A world (world s) s) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro s _
    exact (normalizedSolution_spec G hir d hd hds hν hrate h (world s)
      (fun i ↦ baselineX ν A world i s) (fun i ↦ baselineR ν rate A world i s)).symm
  rw [he]
  unfold dynkin
  ring

theorem occupation_bound (G : Generator I) (hir : G.Irreducible) (d : I → ℝ)
    (hd : d ᵥ* G.Q = 0) (hds : ∑ i, d i = 1) {ν rate A t : ℝ}
    (hν : 0 < ν) (hrate : 0 < rate) (hA : 0 ≤ A) (ht : 0 ≤ t) (h : Quadratic I)
    (world : ℝ → I) (hm : ∀ i, MeasurableSet {t | world t = i}) (initial : I) :
    |∫ s in 0..t, path h ν rate A world (world s) s-average G d ν rate A h| ≤
      2*bound (normalizedSolution G d ν rate A h) A +
      |dynkin (normalizedSolution G d ν rate A h) G ν rate A world initial t| := by
  have he := occupation_identity G hir d hd hds (A := A) hν hrate h world initial t
  rw [he]
  have h0 := path_bound (normalizedSolution G d ν rate A h) hν hrate hA
    (le_refl 0) world hm initial
  have ht' := path_bound (normalizedSolution G d ν rate A h) hν hrate hA ht world hm (world t)
  have hs := abs_add_le
    (path (normalizedSolution G d ν rate A h) ν rate A world initial 0 -
      path (normalizedSolution G d ν rate A h) ν rate A world (world t) t)
    (dynkin (normalizedSolution G d ν rate A h) G ν rate A world initial t)
  have hb := (abs_sub _ _).trans (add_le_add h0 ht')
  linarith

end Quadratic
end
end MindFormal.A617Judgment.Episodes
