import MindFormal.Example.TaskPreparations.CheckingMargins
set_option linter.style.header false

/-! The high/low commitment and feature-deletion margins of MT18.5. -/
namespace MindFormal.TaskPreparations
noncomputable section
open Set

theorem design_high_margins :
    16 / 100 + 1 / 1000000 < designRef (1 / 10) (1 / 10) 10 6 ∧
    ∀ t ∈ Icc (0 : ℝ) 10, ∀ j : Fin 10, j = 4 ∨ j = 5 →
      designRef (1 / 10) (1 / 10) t j < 16 / 100 - 1 / 1000000 := by
  have hm := checking_good_margins (by norm_num : (21 / 200 : ℝ) ≤ 3 / 20)
  constructor
  · convert hm.1 using 1 ; norm_num [designRef, conclusion]
  · intro t ht j hj
    rcases hj with rfl | rfl
    · convert hm.2.2 t ht using 1 ; norm_num [designRef, lure]
    · have hh := (HKJ_bounds ht.1).2.2.2
      norm_num [designRef]
      linarith

theorem design_low_margins :
    1 / 10 + 1 / 1000000 < designRef (1 / 10) (1 / 10) 1 4 ∧
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ j : Fin 10, j = 5 ∨ j = 6 →
      designRef (1 / 10) (1 / 10) t j < 1 / 10 - 1 / 1000000 := by
  have he := PageBank.exp_neg_one_bound
  have he0 : (36 / 100 : ℝ) < Real.exp (-1) := by
    rw [Real.exp_neg, inv_eq_one_div, lt_div_iff₀ (Real.exp_pos _)]
    nlinarith [Real.exp_one_lt_d9]
  constructor
  · norm_num [designRef, H, K]
    linarith
  · intro t ht j hj
    rcases hj with rfl | rfl
    · have hh := (HKJ_bounds ht.1).2.2.2
      norm_num [designRef]
      linarith
    · have hmH : Monotone H := monotone_of_hasDerivAt_nonneg H_deriv
        (fun s ↦ (Real.exp_pos _).le)
      have hmK : Monotone K := monotone_of_hasDerivAt_nonneg K_deriv (fun s ↦ by positivity)
      have hh := hmH ht.2
      have hk := hmK ht.2
      norm_num [designRef]
      dsimp [H, K] at hh hk ⊢
      nlinarith

theorem design_deleted_margin {f g t : ℝ}
    (hfg : f + g = 1 / 10) (ht : 0 ≤ t) :
    designRef f g t 6 < 16 / 100 - 1 / 1000000 := by
  have h := HKJ_bounds ht
  norm_num [designRef, hfg]
  linarith [h.2.1, h.2.2.1, h.2.2.2]

end
end MindFormal.TaskPreparations
