import MindFormal.Example.A695LearningValue.LearningRecallPaths
import MindFormal.Tools.ReflectedOU.Clock

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.LearningLeading
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology A595Carried.Omission
open scoped NNReal

theorem recallStep_pos (n : ℕ) : 0 < recallStep n := by
  unfold recallStep
  positivity

theorem recallM_linear (a L : ℝ) :
    Tendsto (fun n ↦ recallM n*recallH a L n) atTop (𝓝 0) := by
  have ht := recall_half_exp_tendsto.mul (recall_half_exp_linear a L)
  convert ht using 1
  · funext n
    unfold recallM
    rw [← mul_assoc,← Real.exp_add]
    congr 2
    ring
  · norm_num

theorem recallM_radius (a L : ℝ) :
    Tendsto (fun n ↦ recallM n*recallRadius a L n) atTop (𝓝 0) := by
  convert (recallM_linear a L).add ((recallM_linear 0 0).const_mul (1/2)) using 1
  · funext n
    unfold recallRadius recallH
    ring
  · norm_num

theorem recallK_tendsto (a L : ℝ) : Tendsto (recallK a L) atTop (𝓝 0) := by
  convert ((recallM_linear a L).const_mul 16).add
    (((recallM_tendsto.pow 2).mul (recallM_radius a L)).const_mul 2) using 1
  · funext n
    unfold recallK
    ring
  · norm_num

theorem recallH_pos {a L : ℝ} (ha : 0 ≤ a) (hL : 0 ≤ L) (n : ℕ) :
    0 < recallH a L n := by
  unfold recallH
  linarith [recallStep_pos n]

theorem recallRadius_pos {a L : ℝ} (ha : 0 ≤ a) (hL : 0 ≤ L) (n : ℕ) :
    0 < recallRadius a L n := by
  unfold recallRadius
  linarith [recallH_pos ha hL n,recallStep_pos n]

theorem recall_radius_price {a L : ℝ} (ha : 0 ≤ a) (hL : 0 ≤ L) (n : ℕ) :
    Real.exp (-(recallRadius a L n)^2/(2*recallH a L n)) ≤ (recallM n)^4 := by
  rw [← recall_exp_mul n 4]
  apply Real.exp_le_exp.mpr
  have hH := recallH_pos ha hL n
  have hs := sq_nonneg (recallH a L n-2*recallStep n)
  unfold recallRadius
  norm_num only [Nat.cast_ofNat]
  apply (div_le_iff₀ (by positivity : 0 < 2*recallH a L n)).mpr
  nlinarith

theorem recall_chi_tendsto (γ : ℝ) :
    Tendsto (fun n ↦ ReflectedOU.chi 1 γ (2*recallStep n)) atTop
      (𝓝 (γ/Real.sqrt 2)) := by
  have hh : Tendsto (fun n ↦ 2*recallStep n) atTop atTop :=
    recallStep_tendsto.const_mul_atTop (by norm_num)
  simpa only [mul_one,Function.comp_def] using
    (ReflectedOU.chi_tendsto (G := γ) (by norm_num : (0 : ℝ) < 1)).comp hh

end
end MindFormal.A695LearningValue.LearningLeading
