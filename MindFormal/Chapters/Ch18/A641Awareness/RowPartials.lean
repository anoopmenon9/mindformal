import MindTag
import MindFormal.Equations.AdmittedMind
import Mathlib.Analysis.Calculus.Deriv.Pow

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A641Awareness
noncomputable section
open scoped BigOperators

/-- Complete positive-row reference, retaining the entire presence load. -/
def balancedEntry {C : Type*} [Fintype C] (β e xi : ℝ) (p x : C → ℝ) (j : C) : ℝ :=
  ((1-β)*e+β*xi)*p j/((1-β)*(∑ d,p d*x d)+β*xi)

theorem sum_presence_update {C : Type*} [Fintype C] [DecidableEq C]
    (p x : C → ℝ) (d : C) (c : ℝ) :
    (∑ k,Function.update p d c k*x k)=(∑ k,p k*x k)+(c-p d)*x d := by
  have he : (fun k ↦ Function.update p d c k*x k)=
      Function.update (fun k ↦ p k*x k) d (c*x d) := by
    funext k
    by_cases hk : k=d
    · subst k; simp only [Function.update_self]
    · simp only [Function.update_of_ne hk]
  have ho := Finset.sum_update_of_mem (Finset.mem_univ d) (fun k ↦ p k*x k) (p d*x d)
  simp only [Function.update_eq_self] at ho
  rw [he,Finset.sum_update_of_mem (Finset.mem_univ d),ho]
  ring

variable {C : Type*} [Fintype C] [DecidableEq C]
  (β e xi : ℝ) (p x : C → ℝ) (j : C)

omit [DecidableEq C] in
/-- MC1.7's own-drive derivative, at the full positive-row reference.
The denominator is the entire presence load; the derivative is weakly
positive, and positive exactly at a positive-presence entry when beta<1. -/
@[clause "21.11" 16]
theorem result_21_11_16_L645
    (hβ : β < 1) (hp : 0 ≤ p j)
    (hD : 0 < (1-β)*(∑ d,p d*x d)+β*xi) :
    HasDerivAt (fun u ↦ balancedEntry β u xi p x j)
      ((1-β)*p j/((1-β)*(∑ d,p d*x d)+β*xi)) e ∧
    0 ≤ (1-β)*p j/((1-β)*(∑ d,p d*x d)+β*xi) ∧
    (0 < (1-β)*p j/((1-β)*(∑ d,p d*x d)+β*xi) ↔ 0 < p j) := by
  refine ⟨?_,div_nonneg (mul_nonneg (sub_nonneg.mpr hβ.le) hp) hD.le,?_⟩
  · unfold balancedEntry
    convert (((hasDerivAt_id e).const_mul (1-β)).add_const (β*xi)).mul_const (p j) |>.div_const
      ((1-β)*(∑ d,p d*x d)+β*xi) using 1 <;> simp
  · rw [div_pos_iff_of_pos_right hD,mul_pos_iff_of_pos_left (sub_pos.mpr hβ)]

/-- MC1.7's own-presence partial. The varied coordinate is in both the
numerator and the full denominator; every competing presence is retained. -/
@[clause "21.11" 17]
theorem result_21_11_17_L645
    (hβ0 : 0 < β) (hβ1 : β < 1) (hxi : 0 < xi) (hp : ∀ d,0 ≤ p d)
    (hx : ∀ d,0 ≤ x d) (hU : 0 ≤ (1-β)*e+β*xi) :
    let D := (1-β)*(∑ d,p d*x d)+β*xi
    let U := (1-β)*e+β*xi
    HasDerivAt (fun c ↦ balancedEntry β e xi (Function.update p j c) x j)
      (U*(D-(1-β)*p j*x j)/D^2) (p j) ∧
    0 ≤ U*(D-(1-β)*p j*x j)/D^2 ∧
    (0 < U → 0 < U*(D-(1-β)*p j*x j)/D^2) := by
  dsimp only
  let D := (1-β)*(∑ d,p d*x d)+β*xi
  let U := (1-β)*e+β*xi
  have hsum : p j*x j ≤ ∑ d,p d*x d :=
    Finset.single_le_sum (fun d _ ↦ mul_nonneg (hp d) (hx d)) (Finset.mem_univ j)
  have hD : 0 < D := add_pos_of_nonneg_of_pos
    (mul_nonneg (sub_nonneg.mpr hβ1.le) (Finset.sum_nonneg fun d _ ↦ mul_nonneg (hp d) (hx d)))
    (mul_pos hβ0 hxi)
  have hrest : 0 < D-(1-β)*p j*x j := by
    dsimp [D]
    nlinarith [mul_nonneg (sub_nonneg.mpr hβ1.le) (sub_nonneg.mpr hsum),mul_pos hβ0 hxi]
  have hd := ((((hasDerivAt_id (p j)).sub_const (p j)).mul_const (x j)).const_add
    (∑ d,p d*x d)).const_mul (1-β) |>.add_const (β*xi)
  have he : (1-β)*((∑ d,p d*x d)+(p j-p j)*x j)+β*xi=D := by dsimp [D];ring
  refine ⟨?_,div_nonneg (mul_nonneg hU hrest.le) (sq_nonneg D),?_⟩
  · have hfun : (fun c ↦ balancedEntry β e xi (Function.update p j c) x j)=
        fun c ↦ U*c/((1-β)*((∑ d,p d*x d)+(c-p j)*x j)+β*xi) := by
      funext c
      simp only [balancedEntry,Function.update_self,sum_presence_update,U]
    rw [hfun]
    have h := ((hasDerivAt_id (p j)).const_mul U).div hd
      (by simpa only [id_eq,sub_self,zero_mul,add_zero] using hD.ne')
    convert h using 1 <;> (first | rfl | (dsimp [U,D];ring))
  · intro hu
    exact div_pos (mul_pos hu hrest) (sq_pos_of_pos hD)

/-- MC1.7's competing-presence partial, with the requested receiver
entry's numerator unchanged. The full pool includes the changed competitor. -/
@[clause "21.11" 33]
theorem result_21_11_33_L645 (d : C) (hdj : d ≠ j)
    (hβ : β < 1) (hp : 0 ≤ p j) (hxd : 0 ≤ x d)
    (hU : 0 ≤ (1-β)*e+β*xi)
    (hD : 0 < (1-β)*(∑ k,p k*x k)+β*xi) :
    let D := (1-β)*(∑ k,p k*x k)+β*xi
    let U := (1-β)*e+β*xi
    HasDerivAt (fun c ↦ balancedEntry β e xi (Function.update p d c) x j)
      (-U*(1-β)*p j*x d/D^2) (p d) ∧
    -U*(1-β)*p j*x d/D^2 ≤ 0 ∧
    (0 < U → 0 < p j → 0 < x d → -U*(1-β)*p j*x d/D^2 < 0) := by
  dsimp only
  let D := (1-β)*(∑ k,p k*x k)+β*xi
  let U := (1-β)*e+β*xi
  have hd := ((((hasDerivAt_id (p d)).sub_const (p d)).mul_const (x d)).const_add
    (∑ k,p k*x k)).const_mul (1-β) |>.add_const (β*xi)
  have he : (1-β)*((∑ k,p k*x k)+(p d-p d)*x d)+β*xi=D := by dsimp [D];ring
  refine ⟨?_,?_,?_⟩
  · have hfun : (fun c ↦ balancedEntry β e xi (Function.update p d c) x j)=
        fun c ↦ U*p j/((1-β)*((∑ k,p k*x k)+(c-p d)*x d)+β*xi) := by
      funext c
      simp only [balancedEntry,Function.update_of_ne hdj.symm,sum_presence_update,U]
    rw [hfun]
    have h := (hasDerivAt_const (p d) (U*p j)).div hd
      (by simpa only [id_eq,sub_self,zero_mul,add_zero] using hD.ne')
    convert h using 1 <;> (first | rfl | (dsimp [U,D];ring))
  · apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg D)
    have h := mul_nonneg (mul_nonneg (mul_nonneg hU (sub_nonneg.mpr hβ.le)) hp) hxd
    nlinarith
  · intro hu hp' hx'
    apply div_neg_of_neg_of_pos _ (sq_pos_of_pos hD)
    have h := mul_pos (mul_pos (mul_pos hu (sub_pos.mpr hβ)) hp') hx'
    nlinarith

end
end MindFormal.A641Awareness
