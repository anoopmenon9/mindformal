import Mathlib
set_option linter.style.header false

/-! Banach-operator exponential estimates and an evaluated eigenvector law.
The bounds come from the convergent power series, not supplied constants. -/
namespace MindFormal.ConditionalNewsChain
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [Nontrivial V]

omit [CompleteSpace V] in
theorem operator_exp_norm (A : V →L[ℝ] V) : ‖NormedSpace.exp A‖ ≤ Real.exp ‖A‖ := by
  have hs := NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) A
  have hr : Summable (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ * ‖A‖ ^ n) := by
    simpa only [smul_eq_mul] using
      (NormedSpace.expSeries_summable' (𝕂 := ℝ) ‖A‖)
  rw [NormedSpace.exp_eq_tsum ℝ]
  calc
    _ ≤ ∑' n : ℕ, ‖(n.factorial : ℝ)⁻¹ • A ^ n‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' n : ℕ, (n.factorial : ℝ)⁻¹ * ‖A‖ ^ n := by
      apply Summable.tsum_le_tsum _ hs hr
      intro n
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (n.factorial : ℝ)⁻¹)]
      exact mul_le_mul_of_nonneg_left (norm_pow_le A n) (by positivity)
    _ = Real.exp ‖A‖ := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
      rfl

omit [Nontrivial V] in
theorem operator_exp_eigen (A : V →L[ℝ] V) (v : V) (lam : ℝ) (he : A v = lam • v) :
    NormedSpace.exp A v = Real.exp lam • v := by
  have hp (n : ℕ) : (A ^ n) v = lam ^ n • v := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, mul_apply_eq_comp, he, map_smul, ih, smul_smul, pow_succ]
      congr 1
      ring
  let ev := ContinuousLinearMap.apply ℝ V v
  have hs := NormedSpace.expSeries_summable' (𝕂 := ℝ) A
  rw [NormedSpace.exp_eq_tsum ℝ]
  change ev (∑' n : ℕ, (n.factorial : ℝ)⁻¹ • A ^ n) = _
  rw [ev.map_tsum hs]
  change (∑' n : ℕ, (n.factorial : ℝ)⁻¹ • (A ^ n) v) = _
  simp_rw [hp, smul_smul]
  have hr : Summable (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ * lam ^ n) := by
    simpa only [smul_eq_mul] using (NormedSpace.expSeries_summable' (𝕂 := ℝ) lam)
  rw [hr.tsum_smul_const v]
  congr 1
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
  rfl

end
end MindFormal.ConditionalNewsChain
