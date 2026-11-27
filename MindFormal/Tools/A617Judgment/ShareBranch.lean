import MindFormal.Tools.A617Judgment.ShareTaylor
set_option linter.style.header false

namespace MindFormal.A617Judgment.ShareTaylor
noncomputable section
open scoped BigOperators
variable {N : ℕ}

def masked (m : Fin N → Bool) (d : Fin N → ℝ) : Fin N → ℝ :=
  fun i ↦ if m i then d i else 0

def branchTarget (σ g : ℝ) (a : Fin N → Bool) (z : Fin N → ℝ) : Fin N → ℝ :=
  fun i ↦ if a i then z i/total σ z-g else 0

def branchLinear (σ : ℝ) (a r : Fin N → Bool) (z : Fin N → ℝ) :
    (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ) where
  toFun := fun d i ↦ if a i then differential σ z (masked r d) i else 0
  map_add' := by
    intro d e
    have hm : masked r (d+e)=masked r d+masked r e := by
      ext i
      by_cases h : r i <;> simp [masked,h]
    ext i
    rw [hm]
    by_cases h : a i
    · simp only [h,ite_true,differential,Pi.add_apply,Finset.sum_add_distrib]
      ring
    · simp? [h]
  map_smul' := by
    intro c d
    have hm : masked r (c • d)=c • masked r d := by
      ext i
      by_cases h : r i <;> simp [masked,h]
    ext i
    rw [hm]
    by_cases h : a i
    · simp only [h,ite_true,differential,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
      rw [← Finset.mul_sum]
      ring
    · simp? [h]

theorem masked_bound {D : ℝ} (hD : 0 ≤ D) (m : Fin N → Bool)
    (d : Fin N → ℝ) (hd : ∀ i, |d i| ≤ D) (i : Fin N) : |masked m d i| ≤ D := by
  by_cases h : m i
  · simpa [masked,h] using hd i
  · simp [masked,h,hD]

theorem branchLinear_bound {σ D : ℝ} (hσ : 0 < σ) (hD : 0 ≤ D)
    (a r : Fin N → Bool) (z d : Fin N → ℝ) (hz : ∀ i, 0 ≤ z i)
    (hd : ∀ i, |d i| ≤ D) :
    ‖branchLinear σ a r z d‖ ≤ ((N : ℝ)+1)*D/σ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Real.norm_eq_abs]
  change |if a i then differential σ z (masked r d) i else 0| ≤ _
  by_cases h : a i
  · simpa only [h,ite_true] using differential_bound hσ hD z (masked r d) hz
      (masked_bound hD r d hd) i
  · simp? [h]
    positivity

theorem branch_remainder {σ g D : ℝ} (hσ : 0 < σ) (hD : 0 ≤ D)
    (a r : Fin N → Bool) (z w d : Fin N → ℝ)
    (hz : ∀ i, 0 ≤ z i) (hw : ∀ i, 0 ≤ w i)
    (hd : ∀ i, |d i| ≤ D) (hdiff : w - z = masked r d) :
    ‖branchTarget σ g a w-branchTarget σ g a z-branchLinear σ a r z d‖ ≤
      (N : ℝ)*((N : ℝ)+1)*D^2/σ^2 := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Real.norm_eq_abs]
  by_cases ha : a i
  · have he := remainder_bound hσ hD z w hz hw (by
      intro j
      change |(w-z) j| ≤ D
      rw [hdiff]
      exact masked_bound hD r d hd j) i
    rw [hdiff] at he
    convert he using 1
    dsimp [branchTarget,branchLinear]
    simp only [ha,ite_true]
    congr 1
    ring
  · simp? [branchTarget,branchLinear,ha]
    positivity

end
end MindFormal.A617Judgment.ShareTaylor
