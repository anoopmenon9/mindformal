import MindFormal.Tools.A617Judgment.EpisodeInvariant
set_option linter.style.header false

/-! The computed polynomial average is linear. Its algebra is inherited
from the six actual coefficient arrays, preserving their redundancy. -/
namespace MindFormal.A617Judgment.Episodes
noncomputable section
open Matrix Finset
open scoped BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]
namespace Generator

@[simp] theorem rateSolution_zero (G : Generator I) (z : ℝ) : G.rateSolution z 0 = 0 := by
  simp [rateSolution]

@[simp] theorem rateSolution_zero_fun (G : Generator I) (z : ℝ) :
    G.rateSolution z (fun _ ↦ 0) = 0 := G.rateSolution_zero z

theorem rateSolution_add (G : Generator I) (z : ℝ) (f g : I → ℝ) :
    G.rateSolution z (f+g) = G.rateSolution z f+G.rateSolution z g := by
  simp only [rateSolution,Matrix.mulVec_add]

theorem rateSolution_smul (G : Generator I) (z a : ℝ) (f : I → ℝ) :
    G.rateSolution z (a • f) = a • G.rateSolution z f := by
  simp only [rateSolution,Matrix.mulVec_smul]

end Generator
namespace Quadratic

abbrev Coefficients (I : Type*) := (I → ℝ) × (I → I → ℝ) × (I → I → ℝ) ×
  (I → I → I → ℝ) × (I → I → I → ℝ) × (I → I → I → ℝ)

def coefficientEquiv : Quadratic I ≃ Coefficients I where
  toFun p := (p.c,p.x,p.r,p.xx,p.rx,p.rr)
  invFun z := ⟨z.1,z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2.1,z.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : AddCommGroup (Quadratic I) := coefficientEquiv.addCommGroup
instance : Module ℝ (Quadratic I) := coefficientEquiv.addEquiv.module ℝ

omit [Fintype I] [DecidableEq I] in
@[simp] theorem zero_c : (0 : Quadratic I).c = 0 := rfl
omit [Fintype I] [DecidableEq I] in
@[simp] theorem zero_x : (0 : Quadratic I).x = 0 := rfl
omit [Fintype I] [DecidableEq I] in
@[simp] theorem zero_r : (0 : Quadratic I).r = 0 := rfl
omit [Fintype I] [DecidableEq I] in
@[simp] theorem zero_xx : (0 : Quadratic I).xx = 0 := rfl
omit [Fintype I] [DecidableEq I] in
@[simp] theorem zero_rx : (0 : Quadratic I).rx = 0 := rfl
omit [Fintype I] [DecidableEq I] in
@[simp] theorem zero_rr : (0 : Quadratic I).rr = 0 := rfl
omit [Fintype I] [DecidableEq I] in
@[simp] theorem add_c (p q : Quadratic I) : (p+q).c = p.c+q.c := rfl
omit [Fintype I] [DecidableEq I] in
@[simp] theorem add_x (p q : Quadratic I) : (p+q).x = p.x+q.x := rfl
omit [Fintype I] [DecidableEq I] in
@[simp] theorem add_r (p q : Quadratic I) : (p+q).r = p.r+q.r := rfl
omit [Fintype I] [DecidableEq I] in
@[simp] theorem add_xx (p q : Quadratic I) : (p+q).xx = p.xx+q.xx := rfl
omit [Fintype I] [DecidableEq I] in
@[simp] theorem add_rx (p q : Quadratic I) : (p+q).rx = p.rx+q.rx := rfl
omit [Fintype I] [DecidableEq I] in
@[simp] theorem add_rr (p q : Quadratic I) : (p+q).rr = p.rr+q.rr := rfl
omit [Fintype I] [DecidableEq I] in
@[simp] theorem smul_c (a : ℝ) (p : Quadratic I) : (a • p).c = a • p.c := rfl
omit [Fintype I] [DecidableEq I] in
@[simp] theorem smul_x (a : ℝ) (p : Quadratic I) : (a • p).x = a • p.x := rfl
omit [Fintype I] [DecidableEq I] in
@[simp] theorem smul_r (a : ℝ) (p : Quadratic I) : (a • p).r = a • p.r := rfl
omit [Fintype I] [DecidableEq I] in
@[simp] theorem smul_xx (a : ℝ) (p : Quadratic I) : (a • p).xx = a • p.xx := rfl
omit [Fintype I] [DecidableEq I] in
@[simp] theorem smul_rx (a : ℝ) (p : Quadratic I) : (a • p).rx = a • p.rx := rfl
omit [Fintype I] [DecidableEq I] in
@[simp] theorem smul_rr (a : ℝ) (p : Quadratic I) : (a • p).rr = a • p.rr := rfl

theorem rrSolve_add (G : Generator I) (rate : ℝ) (p q : Quadratic I) (i j : I) :
    rrSolve G rate (p+q) i j = rrSolve G rate p i j+rrSolve G rate q i j := by
  exact G.rateSolution_add _ _ _

theorem rxSolve_add (G : Generator I) (ν rate : ℝ) (p q : Quadratic I) (i j : I) :
    rxSolve G ν rate (p+q) i j = rxSolve G ν rate p i j+rxSolve G ν rate q i j := by
  unfold rxSolve
  rw [← G.rateSolution_add]
  congr 1
  ext s
  simp only [add_rx,Pi.add_apply,rrSolve_add]
  ring

theorem xxSolve_add (G : Generator I) (ν rate : ℝ) (p q : Quadratic I) (i j : I) :
    xxSolve G ν rate (p+q) i j = xxSolve G ν rate p i j+xxSolve G ν rate q i j := by
  unfold xxSolve
  rw [← G.rateSolution_add]
  congr 1
  ext s
  simp only [add_xx,Pi.add_apply,rxSolve_add]
  ring

theorem rSolve_add (G : Generator I) (ν rate A : ℝ) (p q : Quadratic I) (i : I) :
    rSolve G ν rate A (p+q) i = rSolve G ν rate A p i+rSolve G ν rate A q i := by
  unfold rSolve
  rw [← G.rateSolution_add]
  congr 1
  ext s
  simp only [add_r,Pi.add_apply,rxSolve_add]
  ring

theorem xSolve_add (G : Generator I) (ν rate A : ℝ) (p q : Quadratic I) (i : I) :
    xSolve G ν rate A (p+q) i = xSolve G ν rate A p i+xSolve G ν rate A q i := by
  unfold xSolve
  rw [← G.rateSolution_add]
  congr 1
  ext s
  simp only [add_x,Pi.add_apply,rSolve_add,xxSolve_add]
  ring

theorem average_add (G : Generator I) (d : I → ℝ) (ν rate A : ℝ) (p q : Quadratic I) :
    average G d ν rate A (p+q) = average G d ν rate A p+average G d ν rate A q := by
  simp only [average,constantForce,Generator.mean,add_c,Pi.add_apply,xSolve_add]
  simp only [mul_add,Finset.sum_add_distrib]
  ring

theorem rrSolve_smul (G : Generator I) (rate a : ℝ) (p : Quadratic I) (i j : I) :
    rrSolve G rate (a • p) i j = a • rrSolve G rate p i j := by
  exact G.rateSolution_smul _ _ _

theorem rxSolve_smul (G : Generator I) (ν rate a : ℝ) (p : Quadratic I) (i j : I) :
    rxSolve G ν rate (a • p) i j = a • rxSolve G ν rate p i j := by
  unfold rxSolve
  rw [← G.rateSolution_smul]
  congr 1
  ext s
  simp only [smul_rx,Pi.smul_apply,smul_eq_mul,rrSolve_smul]
  ring

theorem xxSolve_smul (G : Generator I) (ν rate a : ℝ) (p : Quadratic I) (i j : I) :
    xxSolve G ν rate (a • p) i j = a • xxSolve G ν rate p i j := by
  unfold xxSolve
  rw [← G.rateSolution_smul]
  congr 1
  ext s
  simp only [smul_xx,Pi.smul_apply,smul_eq_mul,rxSolve_smul]
  ring

theorem rSolve_smul (G : Generator I) (ν rate A a : ℝ) (p : Quadratic I) (i : I) :
    rSolve G ν rate A (a • p) i = a • rSolve G ν rate A p i := by
  unfold rSolve
  rw [← G.rateSolution_smul]
  congr 1
  ext s
  simp only [smul_r,Pi.smul_apply,smul_eq_mul,rxSolve_smul]
  ring

theorem xSolve_smul (G : Generator I) (ν rate A a : ℝ) (p : Quadratic I) (i : I) :
    xSolve G ν rate A (a • p) i = a • xSolve G ν rate A p i := by
  unfold xSolve
  rw [← G.rateSolution_smul]
  congr 1
  ext s
  simp only [smul_x,Pi.smul_apply,smul_eq_mul,rSolve_smul,xxSolve_smul]
  ring

theorem average_smul (G : Generator I) (d : I → ℝ) (ν rate A a : ℝ) (p : Quadratic I) :
    average G d ν rate A (a • p) = a*average G d ν rate A p := by
  simp only [average,constantForce,Generator.mean,smul_c,Pi.smul_apply,smul_eq_mul,xSolve_smul]
  simp only [mul_add]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  ring


def averageMap (G : Generator I) (d : I → ℝ) (ν rate A : ℝ) : Quadratic I →ₗ[ℝ] ℝ where
  toFun := average G d ν rate A
  map_add' := average_add G d ν rate A
  map_smul' a p := by
    simpa only [RingHom.id_apply,smul_eq_mul] using average_smul G d ν rate A a p

omit [Fintype I] [DecidableEq I] in
theorem neg_eq_neg (p : Quadratic I) : neg p = -p := rfl

theorem average_generator (G : Generator I) (d : I → ℝ)
    (hd : d ᵥ* G.Q = 0) {ν rate A : ℝ} (hν : 0 < ν) (hrate : 0 < rate)
    (p : Quadratic I) : average G d ν rate A (generator G ν rate A p) = 0 := by
  have hh := average_neg_generator G d hd (A := A) hν hrate p
  change averageMap G d ν rate A (neg (generator G ν rate A p)) = 0 at hh
  rw [neg_eq_neg,map_neg] at hh
  exact neg_eq_zero.mp hh

omit [DecidableEq I] in
theorem eval_add (p q : Quadratic I) (s : I) (x r : I → ℝ) :
    eval (p+q) s x r = eval p s x r+eval q s x r := by
  simp only [eval,add_c,add_x,add_r,add_xx,add_rx,add_rr,Pi.add_apply,
    add_mul,Finset.sum_add_distrib]
  ring

omit [DecidableEq I] in
theorem eval_smul (a : ℝ) (p : Quadratic I) (s : I) (x r : I → ℝ) :
    eval (a • p) s x r = a*eval p s x r := by
  simp only [eval,smul_c,smul_x,smul_r,smul_xx,smul_rx,smul_rr,Pi.smul_apply,smul_eq_mul]
  simp only [mul_assoc,← Finset.mul_sum]
  ring

omit [DecidableEq I] in
def evalMap (s : I) (x r : I → ℝ) : Quadratic I →ₗ[ℝ] ℝ where
  toFun p := eval p s x r
  map_add' p q := eval_add p q s x r
  map_smul' a p := by simpa only [RingHom.id_apply,smul_eq_mul] using eval_smul a p s x r

end Quadratic
end
end MindFormal.A617Judgment.Episodes
