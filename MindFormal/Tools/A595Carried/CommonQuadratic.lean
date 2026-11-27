import Mathlib

set_option linter.style.header false

namespace MindFormal.A595Carried
noncomputable section
open Set Filter
open scoped Topology

/-- Testing both signs of arbitrarily small displacements removes the linear
term. The quadratic coefficient is then tested at a unit displacement. -/
theorem linear_quadratic_nonpos_iff (a b : ℝ) :
    (∀ t : ℝ, t * a - t ^ 2 * b ≤ 0) ↔ a = 0 ∧ 0 ≤ b := by
  constructor
  · intro h
    have hm : IsLocalMax (fun t : ℝ ↦ t * a - t ^ 2 * b) 0 := by
      exact Filter.Eventually.of_forall fun t ↦ by simpa using h t
    have hd := ((hasDerivAt_id (0 : ℝ)).mul_const a).sub
      (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const b)
    have ha : a = 0 := by simpa using hm.hasDerivAt_eq_zero hd
    exact ⟨ha, by simpa [ha] using h 1⟩
  · rintro ⟨rfl, hb⟩ t
    nlinarith [sq_nonneg t]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def quadraticDistance (P : E →L[ℝ] E) (center x : E) : ℝ :=
  (1 / 2 : ℝ) * inner ℝ (P (x - center)) (x - center)

/-- The derivative retains the complete affine forcing. Symmetry is the
stated metric hypothesis, not symmetry of the affine writer. -/
theorem quadraticDistance_hasDerivAt (P : E →L[ℝ] E)
    (hP : ∀ x y, inner ℝ (P x) y = inner ℝ x (P y))
    (center : E) {x : ℝ → E} {v : E} {t : ℝ} (hx : HasDerivAt x v t) :
    HasDerivAt (fun s ↦ quadraticDistance P center (x s))
      (inner ℝ (P (x t - center)) v) t := by
  have hz := hx.sub_const center
  have hd := (HasDerivAt.inner ℝ (P.hasFDerivAt.comp_hasDerivAt t hz) hz).const_mul
    (1 / 2 : ℝ)
  convert hd using 1
  · rfl
  · dsimp only [Function.comp_apply]
    rw [hP, real_inner_comm (P v)]
    ring

/-- RC6.3 at arbitrary dimension: all starts and a fixed positive metric
are equivalent to a common center and a nonnegative symmetric quadratic
contraction. No symmetry of L is assumed. -/
theorem affine_quadratic_iff (P : E ≃L[ℝ] E) (L : E →L[ℝ] E)
    (center d : E) :
    (∀ x : E, inner ℝ (P (x - center)) (d - L x) ≤ 0) ↔
      d = L center ∧ ∀ z : E, 0 ≤ inner ℝ (P z) (L z) := by
  constructor
  · intro h
    have ht (z : E) (t : ℝ) :
        t * inner ℝ (P z) (d - L center) -
          t ^ 2 * inner ℝ (P z) (L z) ≤ 0 := by
      have hh := h (center + t • z)
      convert hh using 1
      simp only [add_sub_cancel_left, map_smul, map_add, inner_smul_left,
        inner_sub_right, inner_add_right, inner_smul_right, RCLike.conj_to_real]
      ring
    have hz (z : E) := (linear_quadratic_nonpos_iff _ _).mp (ht z)
    have hzero : d - L center = 0 := by
      have hh := (hz (P.symm (d - L center))).1
      rw [P.apply_symm_apply] at hh
      exact inner_self_eq_zero.mp hh
    exact ⟨sub_eq_zero.mp hzero, fun z ↦ (hz z).2⟩
  · rintro ⟨rfl, hL⟩ x
    have he : L center - L x = -(L (x - center)) := by simp
    rw [he, inner_neg_right]
    exact neg_nonpos.mpr (hL (x - center))

/-- The symmetric matrix in RC6.3, expressed without selecting a basis. -/
def contractionForm [CompleteSpace E] (P L : E →L[ℝ] E) : E →L[ℝ] E :=
  P.comp L + L.adjoint.comp P

theorem contractionForm_apply [CompleteSpace E] (P L : E →L[ℝ] E)
    (hP : ∀ x y, inner ℝ (P x) y = inner ℝ x (P y)) (z : E) :
    inner ℝ z (contractionForm P L z) = 2 * inner ℝ (P z) (L z) := by
  simp only [contractionForm, add_apply,
    ContinuousLinearMap.comp_apply, inner_add_right,
    ContinuousLinearMap.adjoint_inner_right, ← hP, real_inner_comm (L z)]
  ring

theorem affine_family_quadratic_iff [CompleteSpace E] {Z : Type*}
    (P : E ≃L[ℝ] E) (hP : ∀ x y, inner ℝ (P x) y = inner ℝ x (P y))
    (L : Z → E →L[ℝ] E) (d : Z → E) (center : E) :
    (∀ z x, inner ℝ (P (x - center)) (d z - L z x) ≤ 0) ↔
      ∀ z, d z = L z center ∧
        ∀ v, 0 ≤ inner ℝ v (contractionForm P.toContinuousLinearMap (L z) v) := by
  constructor
  · intro h z
    obtain ⟨hc, hq⟩ := (affine_quadratic_iff P (L z) center (d z)).mp (h z)
    refine ⟨hc, fun v ↦ ?_⟩
    rw [contractionForm_apply P.toContinuousLinearMap (L z) hP]
    exact mul_nonneg (by norm_num) (hq v)
  · intro h z
    apply (affine_quadratic_iff P (L z) center (d z)).mpr
    refine ⟨(h z).1, fun v ↦ ?_⟩
    have hh := (h z).2 v
    rw [contractionForm_apply P.toContinuousLinearMap (L z) hP] at hh
    change 0 ≤ 2 * inner ℝ (P v) (L z v) at hh
    linarith

/-- A changing experience index is allowed at every differentiable time. -/
theorem affine_switching_antitone {Z : Type*}
    (P : E →L[ℝ] E) (hP : ∀ x y, inner ℝ (P x) y = inner ℝ x (P y))
    (L : Z → E →L[ℝ] E) (d : Z → E) (center : E)
    (h : ∀ z, d z = L z center ∧ ∀ v, 0 ≤ inner ℝ (P v) (L z v))
    (x : ℝ → E) (mode : ℝ → Z)
    (hx : ∀ t, HasDerivAt x (d (mode t) - L (mode t) (x t)) t) :
    Antitone (fun t ↦ quadraticDistance P center (x t)) := by
  apply antitone_of_hasDerivAt_nonpos
    (fun t ↦ quadraticDistance_hasDerivAt P hP center (hx t))
  intro t
  change inner ℝ (P (x t - center)) (d (mode t) - L (mode t) (x t)) ≤ 0
  rw [(h (mode t)).1,
    show L (mode t) center - L (mode t) (x t) = -(L (mode t) (x t - center)) by simp,
    inner_neg_right]
  exact neg_nonpos.mpr ((h (mode t)).2 (x t - center))

end
end MindFormal.A595Carried
