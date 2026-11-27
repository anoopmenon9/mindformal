import MindFormal.Example.TaskPreparations.LearnerRun
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Rationally verified margins for MT18.4's first passage and actual
release. The first-passage lower bound covers the entire earlier interval. -/
namespace MindFormal.TaskPreparations
noncomputable section
open Set

theorem learner_exp_lower_endpoint :
    (82628 / 100000 : ℝ) < Real.exp (-(19081 / 100000)) ∧
      Real.exp (-(19081 / 100000)) < 82630 / 100000 := by
  have h := Real.exp_bound (x := -(19081 / 100000 : ℝ)) (by norm_num) (n := 8) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  constructor <;> linarith [abs_le.mp h |>.1, abs_le.mp h |>.2]

theorem learner_exp_upper_endpoint :
    (82605 / 100000 : ℝ) < Real.exp (-(19109 / 100000)) ∧
      Real.exp (-(19109 / 100000)) < 82607 / 100000 := by
  have h := Real.exp_bound (x := -(19109 / 100000 : ℝ)) (by norm_num) (n := 8) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  constructor <;> linarith [abs_le.mp h |>.1, abs_le.mp h |>.2]

theorem learner_exp_one :
    (36787943 / 100000000 : ℝ) < Real.exp (-1) ∧
      Real.exp (-1) < 36787945 / 100000000 := by
  have h := Real.exp_bound (x := (-1 : ℝ)) (by norm_num) (n := 14) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  constructor <;> linarith [abs_le.mp h |>.1, abs_le.mp h |>.2]

theorem learner_exp_tenth :
    (90483741 / 100000000 : ℝ) < Real.exp (-(1 / 10)) ∧
      Real.exp (-(1 / 10)) < 90483743 / 100000000 := by
  have h := Real.exp_bound (x := -(1 / 10 : ℝ)) (by norm_num) (n := 8) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  constructor <;> linarith [abs_le.mp h |>.1, abs_le.mp h |>.2]

theorem learner_criterion_lower {speed t : ℝ} (hs : 0 ≤ speed) (ht : 0 ≤ t)
    (hbefore : speed * t ≤ 19081 / 100000) :
    signedForecast speed t < 3 / 10 - 1 / 1000000 := by
  have he : Real.exp (-(19081 / 100000)) ≤ Real.exp (-speed * t) :=
    Real.exp_le_exp.mpr (by linarith)
  have hl := learner_exp_lower_endpoint.1.trans_le he
  have hu : Real.exp (-speed * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  unfold signedForecast
  nlinarith [sq_nonneg (Real.exp (-speed * t) - 82628 / 100000)]

theorem learner_criterion_upper {speed t : ℝ} (hend : speed * t = 19109 / 100000) :
    3 / 10 + 1 / 1000000 < signedForecast speed t := by
  have he : -speed * t = -(19109 / 100000 : ℝ) := by linarith
  have hh := learner_exp_upper_endpoint
  unfold signedForecast
  rw [he]
  nlinarith [mul_pos (sub_pos.mpr hh.1) (sub_pos.mpr hh.2)]

theorem learner_release_margins :
    1 / 5 + 1 / 1000000 < learnerScore 1 1 1 ∧
    learnerScore 1 1 0 + 2 / 1000000 < learnerScore 1 1 1 ∧
    1 / 5 + 1 / 1000000 < learnerScore (1 / 10) 1 0 ∧
    learnerScore (1 / 10) 1 1 + 2 / 1000000 < learnerScore (1 / 10) 1 0 := by
  have h1 := learner_exp_one
  have h01 := learner_exp_tenth
  have hs (v : ℝ) : learnerScore v 1 1 = 15 / 100 + 75 / 100 * Real.exp (-1) +
      signedForecast v 1 := by
    unfold learnerScore
    rw [add_sub_assoc, signedForecast_eq]
    norm_num [learnerRef]
  have hf (v : ℝ) : learnerScore v 1 0 = 30 / 100 * (1 - Real.exp (-1)) + 9 / 20 := by
    norm_num [learnerScore, learnerRef, learnerValueRef, H]
  rw [hs, hf, hf, hs]
  norm_num [signedForecast]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    nlinarith [mul_pos (sub_pos.mpr h1.1) (sub_pos.mpr h1.2),
      mul_pos (sub_pos.mpr h01.1) (sub_pos.mpr h01.2),
      sq_nonneg (Real.exp (-1) - 36787943 / 100000000),
      sq_nonneg (Real.exp (-(1 / 10)) - 90483741 / 100000000)]

end
end MindFormal.TaskPreparations
