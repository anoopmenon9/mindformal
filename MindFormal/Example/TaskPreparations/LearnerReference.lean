import MindFormal.Example.TaskPreparations.LearnerCoefficients
import MindFormal.Example.TaskPreparations.Convolution
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! MT18.4's separate reward and cost reference equations and complete activity vector. -/
namespace MindFormal.TaskPreparations
noncomputable section
open Set

def learnerTarget : Fin 5 → ℝ := ![30 / 100, 15 / 100, 42 / 100, 0, 0]

theorem learner_reference_deriv (t : ℝ) (i : Fin 5) :
    HasDerivAt (fun s ↦ learnerRef s i) (learnerTarget i - learnerRef t i) t := by
  fin_cases i
  · convert (H_deriv t).const_mul (30 / 100) using 1 <;>
      simp [learnerRef, learnerTarget, H] ; ring
  · convert ((((hasDerivAt_id t).neg.exp).const_mul (75 / 100)).const_add (15 / 100))
      using 1 <;> simp [learnerRef, learnerTarget]
  · convert ((((hasDerivAt_id t).neg.exp).const_mul (22 / 100)).const_sub (42 / 100))
      using 1 <;> simp [learnerRef, learnerTarget]
  · simpa [learnerRef, learnerTarget] using hasDerivAt_const t (0 : ℝ)
  · simpa [learnerRef, learnerTarget] using hasDerivAt_const t (0 : ℝ)

theorem learner_reference_start (i : Fin 5) : learnerRef 0 i = (learnerStart i : ℝ) := by
  fin_cases i <;> norm_num [learnerRef, learnerStart, H]

theorem learner_value_deriv (speed t : ℝ) (i : Fin 5) (b : Fin 2) :
    HasDerivAt (fun s ↦ learnerValueRef speed s i b)
      (if i = 1 then learnerEta speed b * (learnerKappa b - learnerValueRef speed t i b)
        else 0) t := by
  by_cases hi : i = 1
  · subst i
    fin_cases b
    · convert ((((hasDerivAt_id t).const_mul (-2 * speed)).exp).const_sub 1) using 1 <;>
        simp [learnerValueRef, learnerEta, learnerKappa] ; ring
    · convert (((((hasDerivAt_id t).const_mul (-speed)).exp).const_sub 1).const_mul (1 / 10))
        using 1 <;> simp [learnerValueRef, learnerEta, learnerKappa] ; ring
  · simpa [learnerValueRef, hi] using
      hasDerivAt_const t (if i = 0 ∧ b = 0 then (9 / 20 : ℝ) else 0)

theorem learner_value_start (speed : ℝ) (i : Fin 5) (b : Fin 2) :
    learnerValueRef speed 0 i b = (learnerValues i b : ℝ) := by
  by_cases hi : i = 1
  · subst i
    fin_cases b <;> norm_num [learnerValueRef, learnerValues]
  · simp only [learnerValueRef, hi, ite_false, learnerValues]
    split_ifs <;> norm_num

theorem learner_value_bounds {speed t : ℝ} (hs : 0 ≤ speed) (ht : 0 ≤ t)
    (i : Fin 5) (b : Fin 2) : |learnerValueRef speed t i b| ≤ 1 := by
  have he1 := (Real.exp_pos (-speed * t)).le
  have he2 := (Real.exp_pos (-2 * speed * t)).le
  have hu1 : Real.exp (-speed * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hu2 : Real.exp (-2 * speed * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  unfold learnerValueRef
  split_ifs <;> apply abs_le.mpr <;> constructor <;> linarith

theorem learner_eta_bounds {speed : ℝ} (hs : speed ∈ Icc (0 : ℝ) 1) (b : Fin 2) :
    learnerEta speed b ∈ Icc (0 : ℝ) 2 := by
  unfold learnerEta
  split_ifs <;> constructor <;> linarith [hs.1, hs.2]

theorem learner_kappa_bound (b : Fin 2) : |learnerKappa b| ≤ 1 := by
  fin_cases b <;> norm_num [learnerKappa]

end
end MindFormal.TaskPreparations
