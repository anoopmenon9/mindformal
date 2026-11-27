import MindFormal.Equations.CompanionAttention.PoolLower

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A881RecallReports
noncomputable section
open scoped BigOperators

/-- The upper share uses a lower bound on the entire other pool. -/
theorem full_pool_upper {C : Type*} [Fintype C] [DecidableEq C]
    (σ g : ℝ) (J : C → ℝ) (i : C) {Jhi Sminus : ℝ}
    (hσ : 0 < σ) (hJ : ∀ j, 0 ≤ J j) (hS : 0 < Sminus)
    (hi : J i ≤ Jhi) (hother : Sminus ≤ σ + ∑ j ∈ Finset.univ.erase i, J j) :
    normalizedTarget σ g J i ≤ max (Jhi / (Jhi + Sminus) - g) 0 := by
  have hhi : 0 ≤ Jhi := (hJ i).trans hi
  have hp := pool_pos σ J hσ hJ
  have he : pool σ J = J i + (σ + ∑ j ∈ Finset.univ.erase i, J j) := by
    unfold pool
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    ring
  have hh : J i / pool σ J ≤ Jhi / (Jhi + Sminus) := by
    rw [div_le_div_iff₀ hp (add_pos_of_nonneg_of_pos hhi hS), he]
    have h₁ := mul_le_mul_of_nonneg_left hother hhi
    have h₂ := mul_le_mul_of_nonneg_right hi hS.le
    nlinarith
  exact max_le_max (sub_le_sub_right hh g) le_rfl

end
end MindFormal.A881RecallReports
