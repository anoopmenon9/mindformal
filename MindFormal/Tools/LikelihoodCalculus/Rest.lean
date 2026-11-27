import Mathlib
set_option linter.style.header false

namespace MindFormal.LikelihoodCalculus
noncomputable section
open Filter Topology
open scoped BigOperators

theorem clipped_derivative {f : ℝ → ℝ} {f' t : ℝ}
    (hf : HasDerivAt f f' t) (hne : f t ≠ 0) :
    HasDerivAt (fun y ↦ max (f y) 0) (if 0 < f t then f' else 0) t := by
  by_cases hp : 0 < f t
  · rw [ite_eq_left hp]
    apply hf.congr_of_eventuallyEq
    have he : ∀ᶠ y in 𝓝 t, 0 < f y :=
      hf.continuousAt.eventually (isOpen_Ioi.mem_nhds hp)
    exact he.mono fun y hy ↦ max_eq_left hy.le
  · rw [ite_eq_right hp]
    apply (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
    have hn : f t < 0 := lt_of_le_of_ne (le_of_not_gt hp) hne
    have he : ∀ᶠ y in 𝓝 t, f y < 0 :=
      hf.continuousAt.eventually (isOpen_Iio.mem_nhds hn)
    exact he.mono fun y hy ↦ max_eq_right hy.le

variable {C : Type*} [Fintype C] [DecidableEq C]

def targetMask (P g : ℝ) (Z : C → ℝ) (i : C) : ℝ :=
  if 0 < Z i / P - g then 1 else 0

/-- A (I/P-z1ᵀ/P²) Ψ', with the actual complete pool and branch mask. -/
def restJacobian (P g : ℝ) (Z ψ' : C → ℝ) : Matrix C C ℝ :=
  fun i j ↦ targetMask P g Z i *
    ((if i = j then 1 else 0) / P - Z i / P ^ 2) * ψ' j

theorem restJacobian_action (P g : ℝ) (Z ψ' v : C → ℝ) (i : C) :
    (restJacobian P g Z ψ').mulVec v i = targetMask P g Z i *
      (ψ' i * v i / P - Z i * (∑ j, ψ' j * v j) / P ^ 2) := by
  unfold restJacobian Matrix.mulVec dotProduct
  calc
    _ = ∑ j, (if i = j then targetMask P g Z i * (ψ' j * v j) / P else 0) -
        ∑ j, targetMask P g Z i * Z i / P ^ 2 * (ψ' j * v j) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      split_ifs with h <;> simp [h] <;> ring
    _ = _ := by simp [← Finset.mul_sum]; ring

/-- Invertibility is used only after differentiating the complete rest equation. -/
theorem solve_regular_rest (B A : Matrix C C ℝ) (e' X' : C → ℝ)
    (h : X' = B.mulVec (e' + A.mulVec X'))
    (hr : IsUnit (1 - B * A).det) :
    X' = (1 - B * A)⁻¹.mulVec (B.mulVec e') := by
  have he : (1 - B * A).mulVec X' = B.mulVec e' := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
    rw [Matrix.mulVec_add] at h
    exact sub_eq_iff_eq_add.mpr (by simpa [add_comm] using h)
  have hi := congrArg (fun v ↦ (1 - B * A)⁻¹.mulVec v) he
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hr, Matrix.one_mulVec] at hi
  exact hi

end
end MindFormal.LikelihoodCalculus
