import MindFormal.Tools.A617Judgment.EpisodePolynomialLinear
set_option linter.style.header false

/-! Physical monomials in the filtered episode world. Their computed
averages are obtained from the finite inverse, beginning with the complete
world/activity and world/trace cross moments. -/
namespace MindFormal.A617Judgment.Episodes
noncomputable section
open Matrix Finset
open scoped BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]
namespace Quadratic

def worldPolynomial (f : I → ℝ) : Quadratic I := ⟨f,0,0,0,0,0⟩
def xPolynomial (i : I) (f : I → ℝ) : Quadratic I := ⟨0,Pi.single i f,0,0,0,0⟩
def rPolynomial (i : I) (f : I → ℝ) : Quadratic I := ⟨0,0,Pi.single i f,0,0,0⟩
def xxPolynomial (i j : I) (f : I → ℝ) : Quadratic I :=
  ⟨0,0,0,Pi.single i (Pi.single j f),0,0⟩
def rxPolynomial (i j : I) (f : I → ℝ) : Quadratic I :=
  ⟨0,0,0,0,Pi.single i (Pi.single j f),0⟩
def rrPolynomial (i j : I) (f : I → ℝ) : Quadratic I :=
  ⟨0,0,0,0,0,Pi.single i (Pi.single j f)⟩

omit [DecidableEq I] in
@[simp] theorem eval_worldPolynomial (f : I → ℝ) (s : I) (x r : I → ℝ) :
    eval (worldPolynomial f) s x r = f s := by simp [worldPolynomial,eval]
@[simp] theorem eval_xPolynomial (i : I) (f : I → ℝ) (s : I) (x r : I → ℝ) :
    eval (xPolynomial i f) s x r = f s*x i := by
  simp [xPolynomial,eval,Pi.single_apply,ite_apply,ite_mul]
@[simp] theorem eval_rPolynomial (i : I) (f : I → ℝ) (s : I) (x r : I → ℝ) :
    eval (rPolynomial i f) s x r = f s*r i := by
  simp [rPolynomial,eval,Pi.single_apply,ite_apply,ite_mul]
@[simp] theorem eval_xxPolynomial (i j : I) (f : I → ℝ) (s : I) (x r : I → ℝ) :
    eval (xxPolynomial i j f) s x r = f s*x i*x j := by
  simp [xxPolynomial,eval,Pi.single_apply,ite_apply,ite_mul]
@[simp] theorem eval_rxPolynomial (i j : I) (f : I → ℝ) (s : I) (x r : I → ℝ) :
    eval (rxPolynomial i j f) s x r = f s*r i*x j := by
  simp [rxPolynomial,eval,Pi.single_apply,ite_apply,ite_mul]
@[simp] theorem eval_rrPolynomial (i j : I) (f : I → ℝ) (s : I) (x r : I → ℝ) :
    eval (rrPolynomial i j f) s x r = f s*r i*r j := by
  simp [rrPolynomial,eval,Pi.single_apply,ite_apply,ite_mul]

theorem average_worldPolynomial (G : Generator I) (d : I → ℝ) (ν rate A : ℝ) (f : I → ℝ) :
    average G d ν rate A (worldPolynomial f) = Generator.mean d f := by
  unfold average Generator.mean constantForce
  simp [xSolve,rSolve,xxSolve,rxSolve,rrSolve,worldPolynomial]

theorem xSolve_xPolynomial (G : Generator I) (ν rate A : ℝ) (i : I) (f : I → ℝ) (j : I) :
    xSolve G ν rate A (xPolynomial i f) j = if j=i then G.rateSolution ν f else 0 := by
  by_cases hj : j=i <;> simp [xSolve,rSolve,xxSolve,rxSolve,rrSolve,xPolynomial,
    hj]

theorem average_xPolynomial (G : Generator I) (d : I → ℝ) (ν rate A : ℝ) (i : I) (f : I → ℝ) :
    average G d ν rate A (xPolynomial i f) = d i*(ν*A*G.rateSolution ν f i) := by
  unfold average Generator.mean constantForce
  have hc : (xPolynomial i f).c = 0 := rfl
  simp only [hc,Pi.zero_apply,zero_add]
  simp only [xSolve_xPolynomial]
  simp [ite_apply,mul_ite]

theorem rSolve_rPolynomial (G : Generator I) (ν rate A : ℝ) (i : I) (f : I → ℝ) (j : I) :
    rSolve G ν rate A (rPolynomial i f) j = if j=i then G.rateSolution rate f else 0 := by
  by_cases hj : j=i <;> simp [rSolve,rxSolve,rrSolve,rPolynomial,
    hj]

theorem xSolve_rPolynomial (G : Generator I) (ν rate A : ℝ) (i : I) (f : I → ℝ) (j : I) :
    xSolve G ν rate A (rPolynomial i f) j =
      if j=i then G.rateSolution ν (rate • G.rateSolution rate f) else 0 := by
  by_cases hj : j=i <;> simp [xSolve,rSolve,xxSolve,rxSolve,rrSolve,rPolynomial,
    hj]
  rfl

theorem average_rPolynomial (G : Generator I) (d : I → ℝ) (ν rate A : ℝ) (i : I) (f : I → ℝ) :
    average G d ν rate A (rPolynomial i f) =
      d i*(ν*A*G.rateSolution ν (rate • G.rateSolution rate f) i) := by
  unfold average Generator.mean constantForce
  have hc : (rPolynomial i f).c = 0 := rfl
  simp only [hc,Pi.zero_apply,zero_add]
  simp only [xSolve_rPolynomial]
  simp [ite_apply,mul_ite]

end Quadratic
end
end MindFormal.A617Judgment.Episodes
