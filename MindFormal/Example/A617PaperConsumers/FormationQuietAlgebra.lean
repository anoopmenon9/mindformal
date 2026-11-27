import MindFormal.Example.A617PaperConsumers.FormationStrongEnd

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Formation
noncomputable section
open Set

/-- All four clipping cases of the complete A/B quiet pool. The other
four numerators remain nonnegative in the common denominator. -/
theorem quiet_target_sum (J : Fin 6 → ℝ) (hJ : 0 ≤ J) {S : ℝ}
    (hS : 0 ≤ S ∧ S ≤ 803 / 1000)
    (hL0 : 135 / 100 * S - 1 / 100000 ≤ J 0) (hL1 : 135 / 100 * S - 1 / 100000 ≤ J 1)
    (hU0 : J 0 ≤ 145 / 100 * S + 12 / 1000) (hU1 : J 1 ≤ 145 / 100 * S + 12 / 1000)
    (hUs : J 0 + J 1 ≤ 290 / 100 * S + 12 / 1000) :
    normalizedTarget 1 (1 / 10) J 0 + normalizedTarget 1 (1 / 10) J 1 ≤ 97 / 100 * S := by
  have hp := pool_pos 1 J (by norm_num) hJ
  have hP : 1 + J 0 + J 1 ≤ pool 1 J := by
    rw [pool_six]
    have ho : (0 : ℝ) ≤ J 2 + J 3 + J 4 + J 5 :=
      add_nonneg (add_nonneg (add_nonneg (hJ 2) (hJ 3)) (hJ 4)) (hJ 5)
    linarith only [ho]
  have hm1 : 0 ≤ 9 / 10 - (97 / 100) * S := by linarith only [hS.2]
  have hm2 : 0 ≤ 8 / 10 - (97 / 100) * S := by linarith only [hS.2]
  have hpos1 : 0 ≤ 1 / 10 + (97 / 100) * S := by linarith only [hS.1]
  have hpos2 : 0 ≤ 2 / 10 + (97 / 100) * S := by linarith only [hS.1]
  have hsingle (j k : Fin 6) (hjk : J j + J k = J 0 + J 1)
      (hU : J j ≤ 145 / 100 * S + 12 / 1000) (hL : 135 / 100 * S - 1 / 100000 ≤ J k) :
      J j / pool 1 J - 1 / 10 ≤ 97 / 100 * S := by
    apply (sub_le_iff_le_add).mpr
    apply (div_le_iff₀ hp).mpr
    have ha := mul_le_mul_of_nonneg_left hP hpos1
    have hb := mul_le_mul_of_nonneg_left hL hpos1
    have hc := mul_le_mul_of_nonneg_left hU hm1
    nlinarith only [ha, hb, hc, hjk, hS.1, sq_nonneg (S - 1 / 25)]
  have hboth : J 0 / pool 1 J - 1 / 10 + (J 1 / pool 1 J - 1 / 10) ≤ 97 / 100 * S := by
    rw [show J 0 / pool 1 J - 1 / 10 + (J 1 / pool 1 J - 1 / 10) =
      (J 0 + J 1) / pool 1 J - 2 / 10 by ring]
    apply (sub_le_iff_le_add).mpr
    apply (div_le_iff₀ hp).mpr
    have ha := mul_le_mul_of_nonneg_left hP hpos2
    have hb := mul_le_mul_of_nonneg_left hUs hm2
    nlinarith only [ha, hb, hS.1, sq_nonneg (S - 6 / 25)]
  unfold normalizedTarget
  by_cases h0 : 0 ≤ J 0 / pool 1 J - 1 / 10
  · rw [max_eq_left h0]
    by_cases h1 : 0 ≤ J 1 / pool 1 J - 1 / 10
    · rw [max_eq_left h1]
      exact hboth
    · rw [max_eq_right (le_of_not_ge h1), add_zero]
      exact hsingle 0 1 rfl hU0 hL1
  · rw [max_eq_right (le_of_not_ge h0), zero_add]
    by_cases h1 : 0 ≤ J 1 / pool 1 J - 1 / 10
    · rw [max_eq_left h1]
      exact hsingle 1 0 (add_comm _ _) hU1 hL0
    · rw [max_eq_right (le_of_not_ge h1)]
      exact mul_nonneg (by norm_num) hS.1

end
end MindFormal.A617PaperConsumers.Formation
