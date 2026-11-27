import MindFormal.Example.InspectionTiming.Reference

set_option linter.style.header false
set_option linter.style.whitespace false

/-! Strict reference clearances for both native focus windows in paragraph 8. -/
namespace MindFormal.InspectionTiming
noncomputable section
open Set

theorem small_exp_bounds :
    (9047/10000:ℝ) < Real.exp (-(1/10:ℝ)) ∧
    Real.exp (-(3/25:ℝ)) < 887/1000 ∧
    (763/1000:ℝ) < Real.exp (-(27/100:ℝ)) ∧
    Real.exp (-(3/10:ℝ)) < 741/1000 := by
  have h1 := Real.exp_bound (x := -(1/10:ℝ)) (by norm_num) (n := 5) (by norm_num)
  have h2 := Real.exp_bound (x := -(3/25:ℝ)) (by norm_num) (n := 5) (by norm_num)
  have h3 := Real.exp_bound (x := -(27/100:ℝ)) (by norm_num) (n := 7) (by norm_num)
  have h4 := Real.exp_bound (x := -(3/10:ℝ)) (by norm_num) (n := 7) (by norm_num)
  norm_num [Finset.sum_range_succ] at h1 h2 h3 h4
  exact ⟨by linarith [(abs_le.mp h1).1],by linarith [(abs_le.mp h2).2],
    by linarith [(abs_le.mp h3).1],by linarith [(abs_le.mp h4).2]⟩

/-- Every output reference remains far below action qualification through
both focus deadlines. The bound follows from the exponential response. -/
theorem reference_early_score (sequential : Bool) {t : ℝ} (ht : t ∈ Icc 0 (3/10))
    (i : Fin 4) (hi : i.val<3) : reference sequential t i+(utility i:ℝ) ≤ 39/100 := by
  have he := Real.add_one_le_exp (-t)
  have hp := (Real.exp_pos (-t)).le
  cases sequential
  · rw [simultaneous_reference ht.1]
    fin_cases i <;> (norm_num [utility] at *; try linarith)
  · rw [sequential_early_reference ⟨ht.1,by linarith [ht.2]⟩]
    fin_cases i <;> (norm_num [utility] at *; try linarith)

theorem sequential_focus_before {t : ℝ} (ht : t ∈ Icc 0 (1/10)) (i : Fin 4) :
    reference true t i < 3/100-14/10000 := by
  rw [sequential_early_reference ⟨ht.1,by linarith [ht.2]⟩]
  have hm := Real.exp_le_exp.mpr (show -(1/10:ℝ) ≤ -t by linarith [ht.2])
  have hb := small_exp_bounds.1
  fin_cases i <;> norm_num <;> linarith

theorem sequential_focus_at : 3/100+14/10000 < reference true (3/25) 0 := by
  rw [sequential_early_reference (by norm_num)]
  have hb := small_exp_bounds.2.1
  norm_num
  linarith

theorem sequential_focus_rivals {t : ℝ} (ht : t ∈ Icc 0 (3/25)) (i : Fin 4)
    (hi : i≠0) : reference true t i ≤ 3/125 := by
  rw [sequential_early_reference ⟨ht.1,by linarith [ht.2]⟩]
  have he := Real.add_one_le_exp (-t)
  fin_cases i <;> (norm_num at *; try contradiction)
  all_goals linarith [ht.2]

theorem simultaneous_focus_before {t : ℝ} (ht : t ∈ Icc 0 (27/100)) (i : Fin 4) :
    reference false t i < 3/100-1/1000 := by
  rw [simultaneous_reference ht.1]
  have hm := Real.exp_le_exp.mpr (show -(27/100:ℝ) ≤ -t by linarith [ht.2])
  have hb := small_exp_bounds.2.2.1
  fin_cases i <;> norm_num <;> linarith

theorem simultaneous_focus_at (i : Fin 4) (hi : i.val<3) :
    3/100+1/1000 < reference false (3/10) i := by
  rw [simultaneous_reference (by norm_num)]
  have hb := small_exp_bounds.2.2.2
  fin_cases i <;> norm_num at * <;> try linarith

theorem simultaneous_primary_before {t : ℝ} (ht : t ∈ Icc 0 (3/10)) :
    reference false t 3 ≤ 1/50 := by
  rw [simultaneous_reference ht.1]
  have he := Real.add_one_le_exp (-t)
  norm_num
  linarith [ht.2]

end
end MindFormal.InspectionTiming
