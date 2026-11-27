import MindFormal.Tools.A617Judgment.EpisodeInvariant
import MindFormal.Tools.A617Judgment.EpisodeFilters
set_option linter.style.header false

/-! Differential evaluation of the polynomial corrector on the baseline
filter coordinates. -/
namespace MindFormal.A617Judgment.Episodes
noncomputable section
open Matrix Finset
open scoped BigOperators
variable {I : Type*} [Fintype I]
namespace Quadratic

def differential (p : Quadratic I) (s : I) (x r dx dr : I → ℝ) : ℝ :=
  (∑ i, p.x i s*dx i) + (∑ i, p.r i s*dr i) +
    (∑ i, ∑ j, p.xx i j s*(dx i*x j+x i*dx j)) +
    (∑ i, ∑ j, p.rx i j s*(dr i*x j+r i*dx j)) +
    (∑ i, ∑ j, p.rr i j s*(dr i*r j+r i*dr j))

theorem eval_euler_hasDerivAt (p : Quadratic I) (s : I) (x r dx dr : I → ℝ) :
    HasDerivAt (fun t : ℝ ↦ eval p s (fun i ↦ x i+t*dx i) (fun i ↦ r i+t*dr i))
      (differential p s x r dx dr) 0 := by
  have hx (i : I) : HasDerivAt (fun t : ℝ ↦ x i+t*dx i) (dx i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (dx i)).const_add (x i)
  have hr (i : I) : HasDerivAt (fun t : ℝ ↦ r i+t*dr i) (dr i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (dr i)).const_add (r i)
  have hxx (i j : I) : HasDerivAt
      (fun t : ℝ ↦ p.xx i j s*(x i+t*dx i)*(x j+t*dx j))
      (p.xx i j s*(dx i*x j+x i*dx j)) 0 := by
    convert ((hx i).const_mul (p.xx i j s)).mul (hx j) using 1
    simp
    ring
  have hrx (i j : I) : HasDerivAt
      (fun t : ℝ ↦ p.rx i j s*(r i+t*dr i)*(x j+t*dx j))
      (p.rx i j s*(dr i*x j+r i*dx j)) 0 := by
    convert ((hr i).const_mul (p.rx i j s)).mul (hx j) using 1
    simp
    ring
  have hrr (i j : I) : HasDerivAt
      (fun t : ℝ ↦ p.rr i j s*(r i+t*dr i)*(r j+t*dr j))
      (p.rr i j s*(dr i*r j+r i*dr j)) 0 := by
    convert ((hr i).const_mul (p.rr i j s)).mul (hr j) using 1
    simp
    ring
  have h1 := HasDerivAt.fun_sum (u := univ) (fun i _ ↦ (hx i).const_mul (p.x i s))
  have h2 := HasDerivAt.fun_sum (u := univ) (fun i _ ↦ (hr i).const_mul (p.r i s))
  have h3 := HasDerivAt.fun_sum (u := univ) (fun i _ ↦
    HasDerivAt.fun_sum (u := univ) (fun j _ ↦ hxx i j))
  have h4 := HasDerivAt.fun_sum (u := univ) (fun i _ ↦
    HasDerivAt.fun_sum (u := univ) (fun j _ ↦ hrx i j))
  have h5 := HasDerivAt.fun_sum (u := univ) (fun i _ ↦
    HasDerivAt.fun_sum (u := univ) (fun j _ ↦ hrr i j))
  convert! ((((h1.const_add (p.c s)).add h2).add h3).add h4).add h5 using 1

theorem world_linear {J : Type*} [Fintype J] (Q : Matrix I I ℝ)
    (s : I) (c : J → I → ℝ) (f : J → ℝ) :
    (∑ t, Q s t*(∑ i, c i t*f i)) = ∑ i, (Q *ᵥ c i) s*f i := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [Matrix.mulVec,dotProduct,Finset.sum_mul,mul_assoc]

theorem world_quadratic (Q : Matrix I I ℝ) (s : I) (c : I → I → I → ℝ)
    (f g : I → ℝ) :
    (∑ t, Q s t*(∑ i, ∑ j, c i j t*f i*g j)) =
      ∑ i, ∑ j, (Q *ᵥ c i j) s*f i*g j := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  simp only [Matrix.mulVec,dotProduct,Finset.sum_mul,mul_assoc]

theorem world_eval (Q : Matrix I I ℝ) (p : Quadratic I) (s : I) (x r : I → ℝ) :
    (∑ t, Q s t*eval p t x r) =
      (Q *ᵥ p.c) s + (∑ i, (Q *ᵥ p.x i) s*x i) +
      (∑ i, (Q *ᵥ p.r i) s*r i) +
      (∑ i, ∑ j, (Q *ᵥ p.xx i j) s*x i*x j) +
      (∑ i, ∑ j, (Q *ᵥ p.rx i j) s*r i*x j) +
      (∑ i, ∑ j, (Q *ᵥ p.rr i j) s*r i*r j) := by
  simp only [eval,mul_add,Finset.sum_add_distrib]
  rw [world_linear,world_linear,world_quadratic,world_quadratic,world_quadratic]
  rfl

end Quadratic
end
end MindFormal.A617Judgment.Episodes
