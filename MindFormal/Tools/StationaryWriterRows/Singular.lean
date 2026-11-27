import MindFormal.Tools.StationaryWriterRows.Linear
import Mathlib.Analysis.InnerProductSpace.SingularValues
set_option linter.style.header false

namespace MindFormal.StationaryWriterRows
noncomputable section
open scoped RealInnerProductSpace BigOperators
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- Spectral expansion with the actual singular values of A, in descending
order. These are Euclidean/Hilbert norms, not the sup norm on a Pi type. -/
theorem singular_norm_sq (A : V →ₗ[ℝ] V) (v : V) :
    ‖A v‖ ^ 2 = ∑ k : Fin (Module.finrank ℝ V),
      A.singularValues k ^ 2 *
        ⟪A.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl k, v⟫ ^ 2 := by
  let b := A.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl
  have hd (k : Fin (Module.finrank ℝ V)) :
      ⟪b k, (A.adjoint ∘ₗ A) v⟫ =
        A.isSymmetric_adjoint_comp_self.eigenvalues rfl k * ⟪b k, v⟫ := by
    simpa [b, OrthonormalBasis.repr_apply_apply] using
      A.isSymmetric_adjoint_comp_self.eigenvectorBasis_apply_self_apply rfl v k
  calc
    ‖A v‖ ^ 2 = ⟪v, (A.adjoint ∘ₗ A) v⟫ := by
      rw [LinearMap.comp_apply, A.adjoint_inner_right, real_inner_self_eq_norm_sq]
    _ = ∑ k, ⟪v, b k⟫ * ⟪b k, (A.adjoint ∘ₗ A) v⟫ :=
      (b.sum_inner_mul_inner _ _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      rw [hd, real_inner_comm v (b k), ← A.sq_singularValues_fin rfl k]
      ring

theorem singular_norm_bounds (A : V →ₗ[ℝ] V)
    (hdim : 0 < Module.finrank ℝ V) (v : V) :
    A.singularValues (Module.finrank ℝ V - 1) * ‖v‖ ≤ ‖A v‖ ∧
      ‖A v‖ ≤ A.singularValues 0 * ‖v‖ := by
  let b := A.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl
  have hh := b.sum_sq_inner_right v
  have hlo : (A.singularValues (Module.finrank ℝ V - 1)) ^ 2 * ‖v‖ ^ 2 ≤ ‖A v‖ ^ 2 := by
    rw [singular_norm_sq, ← hh, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact pow_le_pow_left₀ (A.singularValues_nonneg _) (A.singularValues_antitone
      (by have := k.isLt; omega)) 2
  have hhi : ‖A v‖ ^ 2 ≤ A.singularValues 0 ^ 2 * ‖v‖ ^ 2 := by
    rw [singular_norm_sq, ← hh, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact pow_le_pow_left₀ (A.singularValues_nonneg _) (A.singularValues_antitone
      (Nat.zero_le _)) 2
  constructor
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    simpa only [mul_pow] using hlo
  · apply le_of_sq_le_sq _ (mul_nonneg (A.singularValues_nonneg 0) (norm_nonneg v))
    simpa only [mul_pow] using hhi

/-- Each eigenvector of A* A is a right singular vector with unit norm and
exact image norm. In particular the first and last attain both constants. -/
theorem singular_direction (A : V →ₗ[ℝ] V) (k : Fin (Module.finrank ℝ V)) :
    let v := A.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl k
    ‖v‖ = 1 ∧ ‖A v‖ = A.singularValues k := by
  dsimp only
  let v := A.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl k
  have hu : ‖v‖ = 1 :=
    A.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl |>.orthonormal.norm_eq_one k
  refine ⟨hu, ?_⟩
  have hs : ‖A v‖ ^ 2 = A.singularValues k ^ 2 := by
    calc
      _ = ⟪v, (A.adjoint ∘ₗ A) v⟫ := by
        rw [LinearMap.comp_apply, A.adjoint_inner_right, real_inner_self_eq_norm_sq]
      _ = _ := by
        rw [A.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis rfl k,
          real_inner_smul_right, real_inner_self_eq_norm_sq, hu,
          ← A.sq_singularValues_fin rfl k]
        simp
  nlinarith [norm_nonneg (A v), A.singularValues_nonneg k]

theorem sharp_residual_bounds (A : V →ₗ[ℝ] V) (hA : Function.Bijective A)
    (hdim : 0 < Module.finrank ℝ V) (error residual : V) (hr : A error = residual) :
    ‖residual‖ / A.singularValues 0 ≤ ‖error‖ ∧
      ‖error‖ ≤ ‖residual‖ / A.singularValues (Module.finrank ℝ V - 1) ∧
      (residual = 0 ↔ error = 0) ∧
      (∃ v : V, ‖v‖ = 1 ∧ ‖A v‖ / A.singularValues 0 = ‖v‖) ∧
      (∃ v : V, ‖v‖ = 1 ∧ ‖v‖ = ‖A v‖ /
        A.singularValues (Module.finrank ℝ V - 1)) := by
  have hp := A.injective_iff_forall_lt_finrank_singularValues_pos.mp hA.1
  have hp0 := hp 0 hdim
  have hpn := hp (Module.finrank ℝ V - 1) (by omega)
  have hb := singular_norm_bounds A hdim error
  rw [hr] at hb
  refine ⟨(div_le_iff₀ hp0).mpr (by nlinarith [hb.2]),
    (le_div_iff₀ hpn).mpr (by nlinarith [hb.1]), ?_, ?_, ?_⟩
  · rw [← hr]
    exact ⟨fun h ↦ hA.1 (h.trans (map_zero A).symm), fun h ↦ by simp [h]⟩
  · let k : Fin (Module.finrank ℝ V) := ⟨0, hdim⟩
    refine ⟨A.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl k,
      (singular_direction A k).1, ?_⟩
    rw [(singular_direction A k).2, (singular_direction A k).1]
    exact div_self hp0.ne'
  · let k : Fin (Module.finrank ℝ V) := ⟨Module.finrank ℝ V - 1, by omega⟩
    refine ⟨A.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl k,
      (singular_direction A k).1, ?_⟩
    rw [(singular_direction A k).2, (singular_direction A k).1]
    exact (div_self hpn.ne').symm

/-- The zero-dimensional case has only the zero error and zero residual;
there are no nonzero singular-vector directions to claim. -/
theorem zero_dimension (A : V →ₗ[ℝ] V) (hdim : Module.finrank ℝ V = 0) (v : V) :
    v = 0 ∧ A v = 0 := by
  have : Subsingleton V := Module.finrank_zero_iff.mp hdim
  exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩

end
end MindFormal.StationaryWriterRows
