/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.GroupsWorld.FiniteAdmission
import Mathlib.Analysis.Normed.Module.FiniteDimension

set_option linter.style.header false

namespace MindFormal.A1647OwnNoiseCover.G01

noncomputable section

open GroupsWorld
open scoped NNReal

variable {N n : ℕ} {T Λ J : Type*} [Fintype J] [Fintype T] [Fintype Λ]

private def asHilbertRow : (J → ℝ) →L[ℝ] HilbertRow J :=
  LinearMap.toContinuousLinearMap {
    toFun := fun a ↦ ⟨a, Memℓp.all _⟩
    map_add' := fun _ _ ↦ Subtype.ext rfl
    map_smul' := fun _ _ ↦ Subtype.ext rfl }

private def asHilbertLoading :
    (CoordinateIndex (Fin N) n T Λ → J → ℝ) →L[ℝ]
      HilbertLoading (CoordinateIndex (Fin N) n T Λ) J :=
  LinearMap.toContinuousLinearMap {
    toFun := finiteLoading
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }

/-- The unchanged finite loading matrix, endowed with the Hilbert row norms
of the original-source interface. -/
def finiteAdmission {I : EquationInstance N n T Λ J} (A : InstanceAdmission I) :
    HSInstanceAdmission I where
  toDeterministicAdmission := deterministicAdmissionOfFinite A
  rows := asHilbertLoading ∘ I.amplitude
  coordinate _ _ _ := rfl
  amplitude_lipschitz := by
    intro R hR
    obtain ⟨K, hK⟩ := A.amplitude_lipschitz R hR
    exact ⟨_, asHilbertLoading.lipschitzWith.comp_lipschitzOnWith hK⟩
  amplitude_growth := by
    obtain ⟨K, hK, hg⟩ := A.amplitude_growth
    refine ⟨‖asHilbertLoading (N := N) (n := n) (T := T) (Λ := Λ) (J := J)‖ * K,
      mul_nonneg (norm_nonneg _) hK, fun z hz ↦ ?_⟩
    rw [mul_assoc]
    exact (asHilbertLoading.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hg z hz) (norm_nonneg _))
  activity_amplitude_bounded := by
    obtain ⟨K, hK⟩ := A.activity_amplitude_bounded
    refine ⟨‖asHilbertRow (J := J)‖ * K, fun z hz i ↦ ?_⟩
    change ‖asHilbertRow (I.amplitude z (.inr (.inl i)))‖ ≤ _
    exact (asHilbertRow.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hK z hz i) (norm_nonneg _))
  activity_noise_present := A.activity_noise_present
  relation_noise_present := A.relation_noise_present
  value_noise_present := A.value_noise_present
  trace_noise_zero := A.trace_noise_zero

end
end MindFormal.A1647OwnNoiseCover.G01
