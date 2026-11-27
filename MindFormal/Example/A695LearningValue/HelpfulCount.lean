import MindFormal.Example.A695LearningValue.HelpfulCertificates

set_option linter.style.header false

namespace MindFormal.A695LearningValue.Helpful
noncomputable section

def maintenanceBudget : ℝ :=
  100*Real.log (1+(7/4)*(Real.exp (1/100)-1))

def initialWaitBudget : ℝ := 1+100*Real.log (3/2)

/-- The zero-link, held-target comparison of 05.15. The experiment
itself retains both writers; this is only the printed deterministic control. -/
def initialCount : ℕ := ⌊min maintenanceBudget initialWaitBudget⌋₊

theorem maintenanceBudget_bounds : 1 < maintenanceBudget ∧ maintenanceBudget < 2 := by
  have hE : 1 < Real.exp (1/100:ℝ) := Real.one_lt_exp_iff.mpr (by norm_num)
  have hA : Real.exp (1/100:ℝ) < 1+(7/4)*(Real.exp (1/100)-1) := by linarith
  have hB : 1+(7/4)*(Real.exp (1/100:ℝ)-1) < Real.exp (2/100) := by
    rw [show (2/100:ℝ) = 1/100+1/100 by ring,Real.exp_add]
    nlinarith [mul_pos (show 0 < Real.exp (1/100:ℝ)-1 by linarith)
      (show 0 < Real.exp (1/100:ℝ)-3/4 by linarith)]
  have hpos := (Real.exp_pos (1/100:ℝ)).trans hA
  have hl := Real.log_lt_log (Real.exp_pos (1/100:ℝ)) hA
  rw [Real.log_exp] at hl
  have hu := (Real.log_lt_iff_lt_exp hpos).mpr hB
  unfold maintenanceBudget
  constructor <;> linarith

theorem initialWaitBudget_gt_two : 2 < initialWaitBudget := by
  have hh := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 3/2 by norm_num)
  norm_num at hh
  unfold initialWaitBudget
  linarith

theorem initialCount_eq_one : initialCount = 1 := by
  apply (Nat.floor_eq_iff' (by decide : (1:ℕ) ≠ 0)).mpr
  norm_num only [Nat.cast_one]
  exact ⟨le_min maintenanceBudget_bounds.1.le (by linarith [initialWaitBudget_gt_two]),
    (min_le_left _ _).trans_lt maintenanceBudget_bounds.2⟩

theorem acquired_from_zero (eps : ℝ) (i j : Fin 2) {t : ℝ} (ht : 0 < t) :
    w eps i j 0=0 ∧ 0 < w eps i j t := by
  refine ⟨initial_w eps i j,?_⟩
  have hzero : lowerW 0=0 := by norm_num [lowerW]
  have hh := lowerW_strictMono ht
  rw [hzero] at hh
  exact hh.trans_le (w_lower_global eps ht.le i j)

/-- The two originally available items survive acquisition and every
subsequent reference time. Thus continuing learning exceeds K₀, rather
than recovering a lost item or supplying an extra available content. -/
theorem reference_count_exceeds_initial (eps : ℝ) :
    initialCount=1 ∧ initialCount<2 ∧
      (∀ i t, 0 ≤ t → 1/5 < x eps i t) ∧
      (∀ i j, w eps i j 0=0) ∧
      (∀ i j t, 0<t → 0<w eps i j t) ∧
      (∀ t i, 1/10≤t → (R eps).pulse t i=0) := by
  refine ⟨initialCount_eq_one,by rw [initialCount_eq_one]; norm_num,?_,initial_w eps,?_,?_⟩
  · intro i t ht
    linarith [x_survives eps i ht]
  · intro i j t ht
    exact (acquired_from_zero eps i j ht).2
  · intro t i ht
    exact pulse_off eps ht i

end
end MindFormal.A695LearningValue.Helpful
