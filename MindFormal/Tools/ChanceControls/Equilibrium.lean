import MindFormal.Tools.ChanceControls.Arithmetic
import MindFormal.Tools.ChanceControls.Protocol
set_option linter.style.header false

/-! The exact square-root equilibrium and its contractive scalar target.
Only the reference is stationary. These estimates are applied to the moving
contrast coordinate during a finite settling continuation. -/
namespace MindFormal.ChanceControls.Arithmetic
noncomputable section

def contrastTarget (P χ d x : ℝ) : ℝ := max (d/(P+χ*x)-1/10) 0

theorem equilibrium_fixed (z : Fin 2) (q : Fin 3) :
    contrastTarget (controlPool q) (coupling z)
      ((6/5)*(![1/12, 1/12, 1/6] q)) (contrast z q) = contrast z q := by
  fin_cases q <;> dsimp only at *
  · fin_cases z <;>
      norm_num [contrastTarget, contrast, coupling, controlContrast, controlPool,
        contrastEquilibrium]
  · fin_cases z <;>
      norm_num [contrastTarget, contrast, coupling, controlContrast, controlPool,
        contrastEquilibrium]
  · have hquad : (controlPool 2 + coupling z*contrast z 2)*(contrast z 2+1/10) =
        (1/5 : ℝ) := by
      have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 1211 by norm_num)
      have hs' := Real.sq_sqrt (show (0 : ℝ) ≤ 1074 by norm_num)
      fin_cases z <;>
        norm_num [contrast, coupling, controlContrast, controlPool, contrastEquilibrium] <;>
        nlinarith
    have hp := total_positive z 2
    change 0 < controlPool 2+coupling z*contrast z 2 at hp
    have hf : (1/5 : ℝ)/(controlPool 2+coupling z*contrast z 2)-1/10 = contrast z 2 := by
      apply (sub_eq_iff_eq_add).mpr
      apply (div_eq_iff (ne_of_gt hp)).mpr
      exact hquad.symm.trans (mul_comm _ _)
    norm_num [contrastTarget] at hf ⊢
    rw [hf, max_eq_left (contrast_nonnegative z 2)]

theorem contrast_contractive {P χ d x y : ℝ}
    (hP : 1 ≤ P) (hχ : 0 ≤ χ) (hχ' : χ ≤ 1 / 2)
    (hd : 0 ≤ d) (hd' : d ≤ 1 / 5) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |contrastTarget P χ d x - contrastTarget P χ d y| ≤ (1/10)*|x-y| := by
  have hPx : 0 < P+χ*x := by nlinarith
  have hPy : 0 < P+χ*y := by nlinarith
  have hprod : 1 ≤ (P+χ*x)*(P+χ*y) := by
    have h1 : 1 ≤ P+χ*x := by nlinarith
    have h2 : 1 ≤ P+χ*y := by nlinarith
    nlinarith
  have hfac : d*χ/((P+χ*x)*(P+χ*y)) ≤ 1/10 := by
    apply (div_le_iff₀ (mul_pos hPx hPy)).mpr
    have hh := mul_le_mul hd' hχ' hχ (by norm_num : (0 : ℝ) ≤ 1/5)
    nlinarith
  unfold contrastTarget
  apply (abs_max_sub_max_le_abs _ _ 0).trans
  have heq : d/(P+χ*x)-1/10-(d/(P+χ*y)-1/10) =
      (d*χ/((P+χ*x)*(P+χ*y)))*(y-x) := by field_simp; ring
  rw [heq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ d*χ/((P+χ*x)*(P+χ*y))),
    abs_sub_comm y x]
  exact mul_le_mul_of_nonneg_right hfac (abs_nonneg _)

theorem exp_two_hundred : Real.exp (-200 : ℝ) ≤ 1/10^12 := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 200) 8
  norm_num [Finset.sum_range_succ] at h
  rw [Real.exp_neg]
  simpa only [one_div] using one_div_le_one_div_of_le
    (by norm_num : (0 : ℝ) < 10^12) (by linarith : (10^12 : ℝ) ≤ Real.exp 200)

theorem exp_nine : Real.exp (-9 : ℝ) < 1/40 := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 9) 3
  norm_num [Finset.sum_range_succ] at h
  rw [Real.exp_neg]
  simpa only [one_div] using
    (one_div_lt (Real.exp_pos 9) (by norm_num : (0 : ℝ) < 1/40)).mpr (by linarith)

end
end MindFormal.ChanceControls.Arithmetic
