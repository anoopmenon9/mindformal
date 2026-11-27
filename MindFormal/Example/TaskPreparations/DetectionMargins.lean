import MindFormal.Example.TaskPreparations.DetectionDynamics
set_option linter.style.header false

/-! Verified interval-wide reference margins for all signal and blank draws.
Rival exclusion holds throughout the search interval, not just at its endpoint. -/
namespace MindFormal.TaskPreparations
noncomputable section
open Set

theorem exp_neg_four : Real.exp (-4) < 1 / 50 := by
  have h1 : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 27 / 10) h1 4
  have he : Real.exp (4 : ℝ) = Real.exp 1 ^ (4 : ℕ) := by
    rw [← Real.exp_nat_mul]; norm_num
  have h50 : (50 : ℝ) < Real.exp 4 := by rw [he]; norm_num at hp ⊢; linarith
  rw [Real.exp_neg]
  simpa only [one_div] using (inv_lt_inv₀ (Real.exp_pos 4) (by norm_num : (0 : ℝ) < 50)).mpr h50

theorem exp_neg_five_thirds : Real.exp (-(5 / 3)) < 1 / 4 := by
  have he : Real.exp (5 / 3 : ℝ) = Real.exp 1 * Real.exp (2 / 3) := by
    rw [← Real.exp_add]; congr 1; ring
  have h1 : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h2 : (5 / 3 : ℝ) ≤ Real.exp (2 / 3) := by linarith [Real.add_one_le_exp (2 / 3)]
  have hm := mul_le_mul h1 h2 (by norm_num : (0 : ℝ) ≤ 5 / 3) (Real.exp_pos 1).le
  have h4 : (4 : ℝ) < Real.exp (5 / 3) := by rw [he]; nlinarith
  rw [Real.exp_neg]
  simpa only [one_div] using (inv_lt_inv₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 4)).mpr h4

theorem absent_sensitive_envelope {μ t : ℝ} (hμ : 9 / 100 ≤ μ) (ht : 0 ≤ t) :
    15 / 100 * H t - μ * J t < 83 / 1000 := by
  have hj := J_nonneg ht
  have hm := mul_le_mul_of_nonneg_right hμ hj
  have hconv := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (t - 5 / 3))
    (Real.exp_pos (-t)).le
  have he : Real.exp (t - 5 / 3) * Real.exp (-t) = Real.exp (-(5 / 3)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [he] at hconv
  have hsmall := exp_neg_five_thirds
  simp only [H, J] at hm ⊢
  nlinarith

theorem detection_present_margins {μ : ℝ} (hμ : μ ∈ Icc (9 / 100 : ℝ) (11 / 100)) :
    9 / 100 + 1 / 1000000 < detectionRef 1 μ 4 2 ∧
    ∀ t ∈ Icc (0 : ℝ) 4, detectionRef 1 μ t 1 < 9 / 100 - 1 / 1000000 := by
  constructor
  · have hh : 98 / 100 < H 4 := by unfold H; linarith [exp_neg_four]
    have hj : 9 / 10 < J 4 := by unfold J; norm_num; linarith [exp_neg_four]
    have hp := mul_le_mul hμ.1 hj.le (by norm_num : (0 : ℝ) ≤ 9 / 10)
      (by linarith [hμ.1] : 0 ≤ μ)
    norm_num [detectionRef]
    nlinarith
  · intro t ht
    have hb := absent_sensitive_envelope hμ.1 ht.1
    norm_num [detectionRef]
    linarith

theorem detection_absent_margins {strength μ : ℝ}
    (hγ0 : 0 ≤ strength * μ) (hγ : strength * μ ≤ 22 / 1000) :
    9 / 100 + 1 / 1000000 < detectionRef strength μ 4 1 ∧
    ∀ t ∈ Icc (0 : ℝ) 4, detectionRef strength μ t 2 < 9 / 100 - 1 / 1000000 := by
  constructor
  · have hh : 98 / 100 < H 4 := by unfold H; linarith [exp_neg_four]
    have hjH := (HKJ_bounds (by norm_num : (0 : ℝ) ≤ 4)).2.2.1
    have hm := mul_le_mul_of_nonneg_left hjH hγ0
    have hbound := mul_le_mul_of_nonneg_right hγ (H_nonneg (by norm_num : (0 : ℝ) ≤ 4))
    norm_num [detectionRef]
    nlinarith
  · intro t ht
    have hh := HKJ_bounds ht.1
    have hJ : J t ≤ 1 := hh.2.2.1.trans hh.2.2.2
    have hm := mul_le_mul_of_nonneg_left hJ hγ0
    norm_num [detectionRef]
    nlinarith [hh.2.2.2]

end
end MindFormal.TaskPreparations
