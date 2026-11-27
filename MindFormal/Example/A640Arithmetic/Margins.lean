import MindFormal.Example.TaskPreparations.CheckingMargins

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640Arithmetic
noncomputable section
open Set TaskPreparations

theorem conclusion_monotone {γ : ℝ} (hγ : 0 ≤ γ) :
    MonotoneOn (conclusion γ) (Ici 0) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun t _ ↦ (((H_deriv t).const_mul (6/100)).add
      ((K_deriv t).const_mul γ)).continuousAt.continuousWithinAt)
    (fun t _ ↦ (((H_deriv t).const_mul (6/100)).add
      ((K_deriv t).const_mul γ)).hasDerivWithinAt)
  intro t _
  positivity

theorem trained_low_margins :
    (1268/10000:ℝ) < lure (15/100) 1 ∧
    conclusion (15/100) 1 < 501/10000 ∧
    ∀ t ∈ Icc (0:ℝ) 1, conclusion (15/100) t < 10/100-1/1000000 := by
  have he : (3677/10000:ℝ) < Real.exp (-1) := by
    rw [Real.exp_neg,inv_eq_one_div,lt_div_iff₀ (Real.exp_pos _)]
    nlinarith [Real.exp_one_lt_d9]
  have hc : conclusion (15/100) 1 < (501/10000:ℝ) := by
    dsimp [conclusion,H,K]
    norm_num at *
    linarith
  refine ⟨?_,hc,fun t ht ↦ ?_⟩
  · dsimp [lure,H,K]
    norm_num at *
    linarith
  · exact ((conclusion_monotone (by norm_num : (0:ℝ) ≤ 15/100)
      ht.1 (by norm_num) ht.2).trans_lt hc).trans (by norm_num)

theorem exp_neg_ten_lower : (1/22200:ℝ) < Real.exp (-10) := by
  have h1 : Real.exp 1 ≤ (68/25:ℝ) := by linarith [Real.exp_one_lt_d9]
  have hp := pow_le_pow_left₀ (Real.exp_pos 1).le h1 10
  have he : Real.exp (10:ℝ) < 22200 := by
    rw [show (10:ℝ)=(10:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact hp.trans_lt (by norm_num)
  rw [Real.exp_neg,inv_eq_one_div,lt_div_iff₀ (Real.exp_pos _)]
  nlinarith

theorem weak_margins {γ : ℝ} (hγ : γ ∈ Icc (0:ℝ) (2/100)) :
    (20004/100000:ℝ) < lure γ 10 ∧
    ∀ t ∈ Icc (0:ℝ) 10, conclusion γ t < 16/100-1/1000000 := by
  constructor
  · have he := PageBank.exp_neg_ten_bound
    have hel := exp_neg_ten_lower
    have hk := (HKJ_bounds (by norm_num : (0:ℝ) ≤ 10)).1
    have hp := mul_le_mul_of_nonneg_right hγ.2 hk
    dsimp [lure,H,K] at *
    nlinarith
  · intro t ht
    have h := HKJ_bounds ht.1
    have hp := mul_le_mul_of_nonneg_right hγ.2 h.1
    dsimp [conclusion]
    nlinarith [h.2.1,h.2.2.1,h.2.2.2]

theorem budget_margins : (20503/100000:ℝ) < lure (15/1000) 10 ∧
    ∀ t ∈ Icc (0:ℝ) 10, conclusion (15/1000) t < 75/1000 := by
  constructor
  · have he := PageBank.exp_neg_ten_bound
    have hel := exp_neg_ten_lower
    dsimp [lure,H,K]
    nlinarith
  · intro t ht
    have h := HKJ_bounds ht.1
    have he := Real.exp_pos (-t)
    dsimp [conclusion,H] at *
    nlinarith [h.2.1,h.2.2.1,h.2.2.2]

end
end MindFormal.A640Arithmetic
