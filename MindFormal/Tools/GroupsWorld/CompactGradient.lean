import MindFormal.Tools.GroupsWorld.FiniteCalculus
set_option linter.style.header false

/-! C² regularity supplies a finite gradient bound on every stopped state
ball. It is derived, not added as a loading-energy hypothesis. -/

namespace MindFormal.GroupsWorld
noncomputable section
open Set

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem norm_stateBasis_le_one (i : I) : ‖stateBasis i‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro j
  by_cases hij : j = i
  · subst j
    simp [stateBasis]
  · simp [stateBasis, Pi.single_eq_of_ne hij]

theorem exists_stateGradient_bound {F : (I → ℝ) → ℝ} (hF : ContDiff ℝ 2 F) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : I → ℝ, ‖x‖ ≤ R → ∀ i, |stateFirst F x i| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : I → ℝ) R).exists_bound_of_continuousOn
    (hF.continuous_fderiv (by norm_num)).continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x hx i ↦ ?_⟩
  have hmem : x ∈ Metric.closedBall (0 : I → ℝ) R := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  rw [← Real.norm_eq_abs]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    ((mul_le_mul_of_nonneg_left (norm_stateBasis_le_one i) (norm_nonneg _)).trans
      (by simpa only [mul_one] using (hC x hmem).trans (le_max_left C 0)))

end
end MindFormal.GroupsWorld
