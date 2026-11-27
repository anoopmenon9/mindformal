import MindFormal.Tools.A617Judgment.EpisodeCentered
set_option linter.style.header false

/-! The degree-two polynomial space used by NC1's baseline filters. The
coefficients are resolved from the highest degree downward. The only zero
rate block is solved by the derived centered finite-chain inverse. -/
namespace MindFormal.A617Judgment.Episodes
noncomputable section
open Matrix Finset
open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

/-- World-indexed coefficients; the last index is the current world state.
Redundant ordered quadratic coefficients avoid any symmetry assumption. -/
@[ext]
structure Quadratic (I : Type*) where
  c : I → ℝ
  x : I → I → ℝ
  r : I → I → ℝ
  xx : I → I → I → ℝ
  rx : I → I → I → ℝ
  rr : I → I → I → ℝ

namespace Quadratic

def eval (p : Quadratic I) (s : I) (x r : I → ℝ) : ℝ :=
  p.c s + (∑ i, p.x i s*x i) + (∑ i, p.r i s*r i) +
    (∑ i, ∑ j, p.xx i j s*x i*x j) +
    (∑ i, ∑ j, p.rx i j s*r i*x j) +
    (∑ i, ∑ j, p.rr i j s*r i*r j)

/-- The full polynomial generator, before any stochastic averaging. -/
def generator (G : Generator I) (ν rate A : ℝ) (p : Quadratic I) : Quadratic I where
  c s := (G.Q *ᵥ p.c) s + ν*A*p.x s s
  x i s := (G.Q *ᵥ p.x i) s - ν*p.x i s + rate*p.r i s +
    ν*A*(p.xx s i s+p.xx i s s)
  r i s := (G.Q *ᵥ p.r i) s - rate*p.r i s + ν*A*p.rx i s s
  xx i j s := (G.Q *ᵥ p.xx i j) s - (2*ν)*p.xx i j s + rate*p.rx i j s
  rx i j s := (G.Q *ᵥ p.rx i j) s - (rate+ν)*p.rx i j s +
    rate*(p.rr i j s+p.rr j i s)
  rr i j s := (G.Q *ᵥ p.rr i j) s - (2*rate)*p.rr i j s

/-- Recursive finite linear algebra for the Poisson coefficient. -/
def rrSolve (G : Generator I) (rate : ℝ) (h : Quadratic I) (i j : I) : I → ℝ :=
  G.rateSolution (2*rate) (h.rr i j)

def rxSolve (G : Generator I) (ν rate : ℝ) (h : Quadratic I) (i j : I) : I → ℝ :=
  G.rateSolution (rate+ν) (fun s ↦ h.rx i j s +
    rate*(rrSolve G rate h i j s+rrSolve G rate h j i s))

def xxSolve (G : Generator I) (ν rate : ℝ) (h : Quadratic I) (i j : I) : I → ℝ :=
  G.rateSolution (2*ν) (fun s ↦ h.xx i j s+rate*rxSolve G ν rate h i j s)

def rSolve (G : Generator I) (ν rate A : ℝ) (h : Quadratic I) (i : I) : I → ℝ :=
  G.rateSolution rate (fun s ↦ h.r i s+ν*A*rxSolve G ν rate h i s s)

def xSolve (G : Generator I) (ν rate A : ℝ) (h : Quadratic I) (i : I) : I → ℝ :=
  G.rateSolution ν (fun s ↦ h.x i s+rate*rSolve G ν rate A h i s+
    ν*A*(xxSolve G ν rate h s i s+xxSolve G ν rate h i s s))

def constantForce (G : Generator I) (ν rate A : ℝ) (h : Quadratic I) (s : I) : ℝ :=
  h.c s+ν*A*xSolve G ν rate A h s s

def average (G : Generator I) (d : I → ℝ) (ν rate A : ℝ) (h : Quadratic I) : ℝ :=
  Generator.mean d (constantForce G ν rate A h)

def solution (G : Generator I) (d : I → ℝ) (ν rate A : ℝ) (h : Quadratic I) : Quadratic I where
  rr := rrSolve G rate h
  rx := rxSolve G ν rate h
  xx := xxSolve G ν rate h
  r := rSolve G ν rate A h
  x := xSolve G ν rate A h
  c := G.centeredSolution d (fun s ↦
    constantForce G ν rate A h s-average G d ν rate A h)

def center (h : Quadratic I) (a : ℝ) : Quadratic I := {h with c := fun s ↦ h.c s-a}

def neg (h : Quadratic I) : Quadratic I where
  c s := -h.c s
  x i s := -h.x i s
  r i s := -h.r i s
  xx i j s := -h.xx i j s
  rx i j s := -h.rx i j s
  rr i j s := -h.rr i j s

/-- The Poisson equation is a conclusion for every degree-two forcing.
Only the primitive finite-generator connectivity, occupancy and rates enter. -/
theorem solution_spec (G : Generator I) (hir : G.Irreducible) (d : I → ℝ)
    (hd : d ᵥ* G.Q = 0) (hds : ∑ i, d i = 1) {ν rate A : ℝ}
    (hν : 0 < ν) (hrate : 0 < rate) (h : Quadratic I) :
    neg (generator G ν rate A (solution G d ν rate A h)) = center h (average G d ν rate A h) := by
  have hc : Generator.mean d (fun s ↦
      constantForce G ν rate A h s-average G d ν rate A h) = 0 := by
    simp only [Generator.mean,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hds,one_mul]
    change average G d ν rate A h-average G d ν rate A h = 0
    exact sub_self _
  have hcc := (G.centeredSolution_spec hir d _ hd hds hc).2
  ext
  · rename_i s
    have hh := congrFun hcc s
    simp only [neg,generator,solution,center,Pi.neg_apply] at hh ⊢
    dsimp [constantForce] at hh ⊢
    linarith
  · rename_i i s
    have hh := G.rateSolution_spec hν
      (fun s ↦ h.x i s+rate*rSolve G ν rate A h i s+
        ν*A*(xxSolve G ν rate h s i s+xxSolve G ν rate h i s s)) s
    change ν*xSolve G ν rate A h i s - (G.Q *ᵥ xSolve G ν rate A h i) s = _ at hh
    dsimp only [neg,generator,solution,center]
    linarith
  · rename_i i s
    have hh := G.rateSolution_spec hrate
      (fun s ↦ h.r i s+ν*A*rxSolve G ν rate h i s s) s
    change rate*rSolve G ν rate A h i s - (G.Q *ᵥ rSolve G ν rate A h i) s = _ at hh
    dsimp only [neg,generator,solution,center]
    linarith
  · rename_i i j s
    have hh := G.rateSolution_spec (by linarith : 0 < 2*ν)
      (fun s ↦ h.xx i j s+rate*rxSolve G ν rate h i j s) s
    change (2*ν)*xxSolve G ν rate h i j s - (G.Q *ᵥ xxSolve G ν rate h i j) s = _ at hh
    dsimp only [neg,generator,solution,center]
    linarith
  · rename_i i j s
    have hh := G.rateSolution_spec (add_pos hrate hν)
      (fun s ↦ h.rx i j s+rate*(rrSolve G rate h i j s+rrSolve G rate h j i s)) s
    change (rate+ν)*rxSolve G ν rate h i j s - (G.Q *ᵥ rxSolve G ν rate h i j) s = _ at hh
    dsimp only [neg,generator,solution,center]
    linarith
  · rename_i i j s
    have hh := G.rateSolution_spec (by linarith : 0 < 2*rate) (h.rr i j) s
    change (2*rate)*rrSolve G rate h i j s - (G.Q *ᵥ rrSolve G rate h i j) s = _ at hh
    dsimp only [neg,generator,solution,center]
    linarith

end Quadratic
end
end MindFormal.A617Judgment.Episodes
