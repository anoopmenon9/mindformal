import MindFormal.Tools.A617Judgment.EpisodeDifferential
set_option linter.style.header false

/-! The coefficient generator agrees with the chain and filter drifts. -/
namespace MindFormal.A617Judgment.Episodes
noncomputable section
open Matrix Finset
open scoped BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]
namespace Quadratic

omit [DecidableEq I] in
theorem transpose_cross_sum (c : I → I → ℝ) (r x : I → ℝ) :
    (∑ i, ∑ j, c j i*r i*x j) = ∑ i, ∑ j, c i j*x i*r j := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

omit [DecidableEq I] in
theorem quadratic_factor (c : I → I → ℝ) (x r : I → ℝ) :
    (∑ i, ∑ j, c i j*(x i*r j)) = ∑ i, x i*(∑ j, c i j*r j) := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem nested_port_sum (f : I → I → ℝ) (s : I) :
    (∑ i, ∑ j, if i = s then f i j else 0) = ∑ j, f s j := by
  rw [Finset.sum_comm]
  simp

theorem eval_generator (G : Generator I) (ν rate A : ℝ) (p : Quadratic I)
    (s : I) (x r : I → ℝ) :
    eval (generator G ν rate A p) s x r =
      (∑ t, G.Q s t*eval p t x r) + differential p s x r
        (fun i ↦ ν*((if i = s then A else 0)-x i))
        (fun i ↦ rate*(x i-r i)) := by
  rw [world_eval]
  simp only [eval,generator,differential]
  simp_rw [add_mul,sub_mul,mul_add,mul_sub,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,mul_assoc]
  simp only [mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simp_rw [← Finset.mul_sum]
  ring_nf
  simp only [mul_ite,ite_mul,mul_zero,zero_mul,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,nested_port_sum]
  rw [transpose_cross_sum (fun i j ↦ rate*p.rr i j s)]
  ring_nf
  simp only [Finset.sum_neg_distrib,mul_assoc,← Finset.mul_sum]
  rw [quadratic_factor (fun i j ↦ p.rr i j s) x r]
  ring

end Quadratic
end
end MindFormal.A617Judgment.Episodes
