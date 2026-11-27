import MindFormal.Tools.A595Carried.CommonQuadratic
import MindTag

set_option linter.style.header false

namespace MindFormal.A595Carried
noncomputable section
open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- 12.24.5, RC6.3. P: E is the finite link-coordinate inner-product space
(the proof also covers any complete real inner-product space), Z indexes the
complete experiences, and L,d are their link-independent affine coefficients.
P is the fixed symmetric positive definite metric; its invertibility is
recorded as a continuous linear equivalence, as holds for every such matrix.
H: hP is symmetry and positive is positive definiteness. No equilibrium,
contraction, successful path or experience-independent native closure is
supplied. C: the derivative of the quadratic distance is nonpositive at every
start for every experience iff all forcings share the stated center and
P L + L-adjoint P is positive semidefinite, with semidefinite interpreted as
its quadratic form. The distance is positive away from its center, its exact
derivative is given for every differentiable path, and every differentiable
switched affine solution obeying the matrix tests has nonincreasing distance.
This is the affine comparison's exact test; native averaging is a separate
conditional-moment obligation. Supplied proof steps: none. -/
@[clause "12.24" 5]
theorem result_12_24_5_L598 {Z : Type*}
    (P : E ≃L[ℝ] E) (hP : ∀ x y, inner ℝ (P x) y = inner ℝ x (P y))
    (positive : ∀ v : E, v ≠ 0 → 0 < inner ℝ (P v) v)
    (L : Z → E →L[ℝ] E) (d : Z → E) (center : E) :
    ((∀ z x, inner ℝ (P (x - center)) (d z - L z x) ≤ 0) ↔
      ∀ z, d z = L z center ∧ ∀ v,
        0 ≤ inner ℝ v (contractionForm P.toContinuousLinearMap (L z) v)) ∧
    (∀ x, x ≠ center → 0 < quadraticDistance P.toContinuousLinearMap center x) ∧
    (∀ (x : ℝ → E) v t, HasDerivAt x v t →
      HasDerivAt (fun s ↦ quadraticDistance P.toContinuousLinearMap center (x s))
        (inner ℝ (P (x t - center)) v) t) ∧
    (∀ (x : ℝ → E) (mode : ℝ → Z),
      (∀ z, d z = L z center ∧ ∀ v,
        0 ≤ inner ℝ v (contractionForm P.toContinuousLinearMap (L z) v)) →
      (∀ t, HasDerivAt x (d (mode t) - L (mode t) (x t)) t) →
      Antitone (fun t ↦ quadraticDistance P.toContinuousLinearMap center (x t))) := by
  refine ⟨affine_family_quadratic_iff P hP L d center, ?_, ?_, ?_⟩
  · intro x hx
    exact mul_pos (by norm_num) (positive (x - center) (sub_ne_zero.mpr hx))
  · intro x v t hx
    exact quadraticDistance_hasDerivAt P.toContinuousLinearMap hP center hx
  · intro x mode hc hx
    apply affine_switching_antitone P.toContinuousLinearMap hP L d center _ x mode hx
    intro z
    refine ⟨(hc z).1, fun v ↦ ?_⟩
    have hh := (hc z).2 v
    rw [contractionForm_apply P.toContinuousLinearMap (L z) hP] at hh
    linarith

end
end MindFormal.A595Carried
