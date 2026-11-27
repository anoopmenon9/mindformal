import MindFormal.Tools.A617Judgment.EpisodePolynomialBasis
import MindFormal.Tools.A617Judgment.EpisodeResolventAlgebra
set_option linter.style.header false

/-! The physical moments follow from the computed polynomial average.
The identities are obtained from the actual generator coefficients, rather
than supplied as stationary-moment hypotheses. -/
namespace MindFormal.A617Judgment.Episodes
noncomputable section
open Matrix Finset
open scoped BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]
namespace Quadratic

omit [Fintype I] [DecidableEq I] in
@[simp] theorem neg_c (p : Quadratic I) : (-p).c = -p.c := rfl
omit [Fintype I] [DecidableEq I] in
@[simp] theorem neg_x (p : Quadratic I) : (-p).x = -p.x := rfl
omit [Fintype I] [DecidableEq I] in
@[simp] theorem neg_r (p : Quadratic I) : (-p).r = -p.r := rfl
omit [Fintype I] [DecidableEq I] in
@[simp] theorem neg_xx (p : Quadratic I) : (-p).xx = -p.xx := rfl
omit [Fintype I] [DecidableEq I] in
@[simp] theorem neg_rx (p : Quadratic I) : (-p).rx = -p.rx := rfl
omit [Fintype I] [DecidableEq I] in
@[simp] theorem neg_rr (p : Quadratic I) : (-p).rr = -p.rr := rfl

theorem generator_xx (G : Generator I) (ν rate A : ℝ) (i j : I) :
    generator G ν rate A (xxPolynomial i j 1) =
      (ν*A) • (xPolynomial j (Pi.single i 1)+xPolynomial i (Pi.single j 1))+
        (-(2*ν)) • xxPolynomial i j 1 := by
  ext <;> simp only [
    generator, mulVec, dotProduct, xxPolynomial, Pi.zero_apply,
    mul_zero, sum_const_zero, add_zero, sub_self, Pi.single_apply,
    ite_apply, Pi.one_apply, zero_add, mul_ite, mul_one,
    sum_ite_irrel, G.row_zero, ite_self, zero_sub, xPolynomial,
    smul_add, neg_smul, add_c, smul_c, smul_zero,
    neg_c, neg_zero, Pi.add_apply, add_x, smul_x,
    neg_x, Pi.smul_apply, smul_ite, smul_eq_mul, add_r,
    smul_r, neg_r, add_xx, smul_xx, neg_xx,
    Pi.neg_apply, add_rx, smul_rx, neg_rx, add_rr,
    smul_rr, neg_rr]
  all_goals (split_ifs <;> simp_all); ring

theorem generator_rx (G : Generator I) (ν rate A : ℝ) (i j : I) :
    generator G ν rate A (rxPolynomial i j 1) =
      rate • xxPolynomial i j 1+(ν*A) • rPolynomial i (Pi.single j 1)+
        (-(rate+ν)) • rxPolynomial i j 1 := by
  ext <;> simp [generator,xxPolynomial,rxPolynomial,rPolynomial,Matrix.mulVec,dotProduct,
    Pi.single_apply,ite_apply,mul_ite,G.row_zero]
  all_goals split_ifs <;> simp_all

theorem generator_rr (G : Generator I) (ν rate A : ℝ) (i j : I) :
    generator G ν rate A (rrPolynomial i j 1) =
      rate • (rxPolynomial i j 1+rxPolynomial j i 1)+
        (-(2*rate)) • rrPolynomial i j 1 := by
  ext <;> simp only [
    generator, mulVec, dotProduct, Pi.zero_apply,
    mul_zero, sum_const_zero, add_zero, sub_self, Pi.single_apply,
    ite_apply, Pi.one_apply, zero_add, mul_ite, mul_one,
    sum_ite_irrel, G.row_zero, ite_self, zero_sub,
    smul_add, neg_smul, add_c, smul_c, smul_zero,
    neg_c, neg_zero, Pi.add_apply, add_x, smul_x,
    neg_x, Pi.smul_apply, smul_ite, smul_eq_mul, add_r,
    smul_r, neg_r, add_xx, smul_xx, neg_xx,
    Pi.neg_apply, add_rx, smul_rx, neg_rx, add_rr,
    smul_rr, neg_rr, rrPolynomial, rxPolynomial]
  all_goals (split_ifs <;> simp_all); ring

theorem average_x_indicator (G : Generator I) (d : I → ℝ) (ν rate A : ℝ) (i j : I) :
    average G d ν rate A (xPolynomial i (Pi.single j 1)) =
      A*d i*G.resolvent ν i j := by
  rw [average_xPolynomial]
  simp [Generator.resolvent,Generator.rateSolution,Matrix.mulVec,dotProduct,Pi.single_apply]
  ring

theorem average_r_indicator (G : Generator I) (d : I → ℝ) {ν rate A : ℝ}
    (hν : 0 < ν) (hrate : 0 < rate) (i j : I) :
    average G d ν rate A (rPolynomial i (Pi.single j 1)) =
      A*d i*(G.resolvent rate*G.resolvent ν) i j := by
  rw [average_rPolynomial]
  have he := congrFun (G.resolvent_product_action ν rate (Pi.single j 1)) i
  rw [G.resolvent_commute hν hrate] at he
  simp only [Matrix.mulVec,dotProduct,Pi.single_apply,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,Pi.smul_apply,smul_eq_mul] at he
  rw [he]
  ring

theorem average_x_one (G : Generator I) (d : I → ℝ) {ν rate A : ℝ}
    (hν : 0 < ν) (i : I) :
    average G d ν rate A (xPolynomial i 1) = A*d i := by
  rw [average_xPolynomial]
  have he := congrFun (G.resolvent_action ν 1) i
  have ho := congrFun (G.resolvent_one hν) i
  rw [he] at ho
  simp only [Pi.smul_apply,smul_eq_mul,Pi.one_apply] at ho
  calc
    d i*(ν*A*G.rateSolution ν 1 i) = A*d i*(ν*G.rateSolution ν 1 i) := by ring
    _ = A*d i := by rw [ho,mul_one]

theorem xx_balance (G : Generator I) (d : I → ℝ) (hd : d ᵥ* G.Q = 0)
    {ν rate A : ℝ} (hν : 0 < ν) (hrate : 0 < rate) (i j : I) :
    (2*ν)*average G d ν rate A (xxPolynomial i j 1) =
      ν*A*(average G d ν rate A (xPolynomial j (Pi.single i 1))+
        average G d ν rate A (xPolynomial i (Pi.single j 1))) := by
  have he := average_generator G d hd (A := A) hν hrate (xxPolynomial i j 1)
  rw [generator_xx,average_add,average_smul,average_smul,average_add] at he
  linarith

theorem rx_balance (G : Generator I) (d : I → ℝ) (hd : d ᵥ* G.Q = 0)
    {ν rate A : ℝ} (hν : 0 < ν) (hrate : 0 < rate) (i j : I) :
    (rate+ν)*average G d ν rate A (rxPolynomial i j 1) =
      rate*average G d ν rate A (xxPolynomial i j 1)+
        ν*A*average G d ν rate A (rPolynomial i (Pi.single j 1)) := by
  have he := average_generator G d hd (A := A) hν hrate (rxPolynomial i j 1)
  simp only [generator_rx,average_add,average_smul] at he
  linarith

theorem rr_balance (G : Generator I) (d : I → ℝ) (hd : d ᵥ* G.Q = 0)
    {ν rate A : ℝ} (hν : 0 < ν) (hrate : 0 < rate) (i j : I) :
    (2*rate)*average G d ν rate A (rrPolynomial i j 1) =
      rate*(average G d ν rate A (rxPolynomial i j 1)+
        average G d ν rate A (rxPolynomial j i 1)) := by
  have he := average_generator G d hd (A := A) hν hrate (rrPolynomial i j 1)
  simp only [generator_rr,average_add,average_smul] at he
  linarith

end Quadratic
end
end MindFormal.A617Judgment.Episodes
