import MindFormal.Tools.A617Judgment.EpisodeDrift
set_option linter.style.header false

/-! Pathwise differentiation and integration of the source polynomial
corrector between episode jumps. All coordinates are the existing baseline
filters; this file imposes no stochastic success or martingale premise. -/
namespace MindFormal.A617Judgment.Episodes
noncomputable section
open Matrix Finset MeasureTheory Filter
open scoped BigOperators Topology
variable {I : Type*} [Fintype I]
namespace Quadratic

theorem finite_sum_ac {J : Type*} [Fintype J] {a b : ℝ}
    (f : J → ℝ → ℝ) (hf : ∀ j, AbsolutelyContinuousOnInterval (f j) a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ ∑ j, f j t) a b := by
  classical
  have hh (u : Finset J) : AbsolutelyContinuousOnInterval (fun t ↦ ∑ j ∈ u, f j t) a b := by
    induction u using Finset.induction with
    | empty =>
      simpa using (ac_const_of (0 : ℝ) (a := a) (b := b))
    | insert j u hj ih =>
      convert! (hf j).fun_add ih using 1
      simp only [Finset.sum_insert hj]
  exact hh univ

theorem eval_path_ac (p : Quadratic I) (s : I) {a b : ℝ} (x r : I → ℝ → ℝ)
    (hx : ∀ i, AbsolutelyContinuousOnInterval (x i) a b)
    (hr : ∀ i, AbsolutelyContinuousOnInterval (r i) a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ eval p s (fun i ↦ x i t) (fun i ↦ r i t)) a b := by
  have h0 := ac_const_of (p.c s) (a := a) (b := b)
  have h1 := finite_sum_ac (fun i t ↦ p.x i s*x i t) (fun i ↦ (hx i).const_mul _)
  have h2 := finite_sum_ac (fun i t ↦ p.r i s*r i t) (fun i ↦ (hr i).const_mul _)
  have h3 := finite_sum_ac (fun i t ↦ ∑ j, p.xx i j s*x i t*x j t)
    (fun i ↦ finite_sum_ac _ (fun j ↦ ((hx i).const_mul _).mul (hx j)))
  have h4 := finite_sum_ac (fun i t ↦ ∑ j, p.rx i j s*r i t*x j t)
    (fun i ↦ finite_sum_ac _ (fun j ↦ ((hr i).const_mul _).mul (hx j)))
  have h5 := finite_sum_ac (fun i t ↦ ∑ j, p.rr i j s*r i t*r j t)
    (fun i ↦ finite_sum_ac _ (fun j ↦ ((hr i).const_mul _).mul (hr j)))
  convert! ((((h0.add h1).add h2).add h3).add h4).add h5 using 1

theorem eval_path_hasDerivAt (p : Quadratic I) (s : I) (x r : I → ℝ → ℝ)
    (dx dr : I → ℝ) (t : ℝ)
    (hx : ∀ i, HasDerivAt (x i) (dx i) t) (hr : ∀ i, HasDerivAt (r i) (dr i) t) :
    HasDerivAt (fun y ↦ eval p s (fun i ↦ x i y) (fun i ↦ r i y))
      (differential p s (fun i ↦ x i t) (fun i ↦ r i t) dx dr) t := by
  have hxx (i j : I) : HasDerivAt (fun y ↦ p.xx i j s*x i y*x j y)
      (p.xx i j s*(dx i*x j t+x i t*dx j)) t := by
    convert ((hx i).const_mul (p.xx i j s)).mul (hx j) using 1
    ring
  have hrx (i j : I) : HasDerivAt (fun y ↦ p.rx i j s*r i y*x j y)
      (p.rx i j s*(dr i*x j t+r i t*dx j)) t := by
    convert ((hr i).const_mul (p.rx i j s)).mul (hx j) using 1
    ring
  have hrr (i j : I) : HasDerivAt (fun y ↦ p.rr i j s*r i y*r j y)
      (p.rr i j s*(dr i*r j t+r i t*dr j)) t := by
    convert ((hr i).const_mul (p.rr i j s)).mul (hr j) using 1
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

theorem eval_path_integral (p : Quadratic I) (s : I) {a b : ℝ}
    (x r dx dr : I → ℝ → ℝ)
    (hx : ∀ i, AbsolutelyContinuousOnInterval (x i) a b)
    (hr : ∀ i, AbsolutelyContinuousOnInterval (r i) a b)
    (hdx : ∀ᵐ t, t ∈ Set.uIcc a b → ∀ i, HasDerivAt (x i) (dx i t) t)
    (hdr : ∀ᵐ t, t ∈ Set.uIcc a b → ∀ i, HasDerivAt (r i) (dr i t) t) :
    eval p s (fun i ↦ x i b) (fun i ↦ r i b)-
      eval p s (fun i ↦ x i a) (fun i ↦ r i a) =
        ∫ t in a..b, differential p s (fun i ↦ x i t) (fun i ↦ r i t)
          (fun i ↦ dx i t) (fun i ↦ dr i t) := by
  rw [← (eval_path_ac p s x r hx hr).integral_deriv_eq_sub]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hdx,hdr] with t hxt hrt ht
  exact (eval_path_hasDerivAt p s x r (fun i ↦ dx i t) (fun i ↦ dr i t) t
    (hxt (Set.uIoc_subset_uIcc ht)) (hrt (Set.uIoc_subset_uIcc ht))).deriv

end Quadratic
end
end MindFormal.A617Judgment.Episodes
