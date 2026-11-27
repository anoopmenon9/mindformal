import MindFormal.Chapters.Ch12.ChainSpectrum
import MindFormal.Tools.ConditionalNewsChain.Dynamics
import Mathlib.Analysis.Normed.Module.FiniteDimension
set_option linter.style.header false

/-! The source's actual reflecting operator, not a supplied diagonalization.
The installed cosine basis is reused at its proved complete signatures. -/
namespace MindFormal.ConditionalNewsChain
noncomputable section
open scoped BigOperators
open Judgment.Chain

def reflecting (m : ℕ) : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) where
  toFun := neighbors
  map_add' x y := by
    ext i
    dsimp [neighbors]
    split_ifs <;> ring
  map_smul' r x := by
    ext i
    dsimp [neighbors]
    split_ifs <;> ring

def coefficient {m : ℕ} (j : Fin m) : (Fin m → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ i, phi j i * x i
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' r x := by
    change (∑ i, phi j i * (r * x i)) = r * ∑ i, phi j i * x i
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

def eigenvalue {m : ℕ} (j : Fin m) : ℝ := Real.cos ((j : ℝ) * Real.pi / (m : ℝ))
def decayRate {m : ℕ} (ν χ : ℝ) (j : Fin m) : ℝ := ν * (1 - χ * eigenvalue j)
def centredPulse {m : ℕ} (a : Fin m) (i : Fin m) : ℝ :=
  (if i = a then 1 else 0) - 1 / (m : ℝ)

theorem reconstruct {m : ℕ} (hm : 0 < m) (x : Fin m → ℝ) (i : Fin m) :
    (∑ j, coefficient j x * phi j i) = x i := by
  change (∑ j, (∑ a, phi j a * x a) * phi j i) = x i
  calc
    _ = ∑ a, (∑ j, phi j i * phi j a) * x a := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = x i := by simp_rw [phi_complete hm]; simp

theorem vector_expansion {m : ℕ} (hm : 0 < m) (x : Fin m → ℝ) :
    x = ∑ j, coefficient j x • phi j := by
  ext i
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using (reconstruct hm x i).symm

theorem reflecting_eigen {m : ℕ} (hm : 0 < m) (j : Fin m) :
    reflecting m (phi j) = eigenvalue j • phi j :=
  funext (phi_eigen hm j)

theorem reflecting_diagonal {m : ℕ} (hm : 0 < m) (x : Fin m → ℝ) :
    reflecting m x = ∑ j, (coefficient j x * eigenvalue j) • phi j := by
  conv_lhs => rw [vector_expansion hm x, map_sum]
  simp_rw [map_smul, reflecting_eigen hm, smul_smul]

theorem coefficient_eigen {m : ℕ} (hm : 0 < m) (j : Fin m) (x : Fin m → ℝ) :
    coefficient j (reflecting m x) = eigenvalue j * coefficient j x := by
  rw [reflecting_diagonal hm x, map_sum]
  simp only [map_smul, smul_eq_mul]
  have ho (k : Fin m) : coefficient j (phi k) = if j = k then 1 else 0 :=
    phi_orthogonal hm j k
  simp_rw [ho]
  simp [mul_comm]

theorem phi_zero {m : ℕ} (hm : 0 < m) (i : Fin m) :
    phi ⟨0, hm⟩ i = Real.sqrt (1 / (m : ℝ)) := by
  simp [phi, modeScale, cosine]

theorem reflecting_sum {m : ℕ} (hm : 0 < m) (x : Fin m → ℝ) :
    (∑ i, reflecting m x i) = ∑ i, x i := by
  have h := coefficient_eigen hm ⟨0, hm⟩ x
  change (∑ i, phi ⟨0, hm⟩ i * reflecting m x i) =
    eigenvalue ⟨0, hm⟩ * ∑ i, phi ⟨0, hm⟩ i * x i at h
  simp_rw [phi_zero hm] at h
  simp only [eigenvalue, Nat.cast_zero, zero_mul, zero_div,
    Real.cos_zero, one_mul, ← Finset.mul_sum] at h
  have hp : 0 < Real.sqrt (1 / (m : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  exact mul_left_cancel₀ hp.ne' h

theorem phi_sum_zero {m : ℕ} (hm : 0 < m) (j : Fin m) (hj : j.val ≠ 0) :
    (∑ i, phi j i) = 0 := by
  have h := phi_orthogonal hm j ⟨0, hm⟩
  have hn : j ≠ ⟨0, hm⟩ := fun e ↦ hj (congrArg Fin.val e)
  rw [ite_eq_right hn] at h
  simp_rw [phi_zero hm] at h
  rw [← Finset.sum_mul] at h
  have hp : 0 < Real.sqrt (1 / (m : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  exact (mul_eq_zero.mp h).resolve_right hp.ne'

theorem pulse_sum {m : ℕ} (hm : 0 < m) (a : Fin m) : (∑ i, centredPulse a i) = 0 := by
  classical
  simp only [centredPulse, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

theorem pulse_coefficient {m : ℕ} (hm : 0 < m) (a j : Fin m) (hj : j.val ≠ 0) :
    coefficient j (centredPulse a) = phi j a := by
  classical
  change (∑ i, phi j i * ((if i = a then 1 else 0) - 1 / (m : ℝ))) = _
  simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.sum_mul, phi_sum_zero hm j hj,
    zero_mul, sub_zero]

theorem decayRate_pos {m : ℕ} {ν χ : ℝ} (hν : 0 < ν) (hχ : 0 ≤ χ) (hχ1 : χ < 1)
    (j : Fin m) : 0 < decayRate ν χ j := by
  have hc : χ * eigenvalue j ≤ χ := by
    dsimp [eigenvalue]
    nlinarith [Real.cos_le_one ((j : ℝ) * Real.pi / (m : ℝ))]
  exact mul_pos hν (by linarith)

theorem reflecting_norm {m : ℕ} (x : Fin m → ℝ) : ‖reflecting m x‖ ≤ ‖x‖ := by
  have hx : ∀ j : Fin m, |x j| ≤ ‖x‖ := by
    intro j
    simpa only [Real.norm_eq_abs] using (norm_le_pi_norm x j)
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
  intro i
  rw [Real.norm_eq_abs]
  exact neighbors_bound x ‖x‖ hx i

end
end MindFormal.ConditionalNewsChain
