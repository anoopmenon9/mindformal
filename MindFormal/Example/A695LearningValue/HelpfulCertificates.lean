import MindFormal.Example.A695LearningValue.HelpfulNative

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Helpful
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

theorem w_lower_global (eps : ℝ) {t : ℝ} (ht : 0 ≤ t) (i j : Fin 2) :
    lowerW t ≤ w eps i j t :=
  w_lower eps ht (fun s hs k ↦ plateau_global eps k hs.1)
    (fun s hs k ↦ by linarith [x_survives eps k hs.1]) i j

theorem w_upper_global (eps : ℝ) {t : ℝ} (ht : 0 ≤ t) (i j : Fin 2) :
    w eps i j t ≤ 10 := by
  by_cases h : t ≤ 1/10
  · exact early_w_upper eps ht h i j
  · exact (w_acquired eps i j (le_of_not_ge h)).2

theorem target_floor (eps : ℝ) {t : ℝ} (ht : 0 ≤ t) (i : Fin 2) :
    max ((32/829)*lowerW t-1/100) 0 ≤ target eps i t := by
  have hq := physical_pulse_budget (R eps) ht
  rw [Fin.sum_univ_two] at hq
  have hh := target_lower eps ht (lowerW_bounds ht).1 (by norm_num : (0:ℝ) ≤ 1)
    hq.2 (fun j ↦ by linarith [x_survives eps j ht])
    (fun j k ↦ ⟨w_lower_global eps ht j k,(w_upper_global eps ht j k).trans (by norm_num)⟩) i
  norm_num only [show (784:ℝ)+45*1=829 by norm_num] at hh
  apply max_le
  · convert hh using 1
    ring
  · exact (target_bounds eps i t).1

theorem lowerW_strictMono : StrictMono lowerW := by
  intro s t hst
  have hh : Real.exp (-(149/5)*t)<Real.exp (-(149/5)*s) :=
    Real.exp_lt_exp.mpr (by linarith)
  unfold lowerW
  linarith

def reachSix : ℝ := (5/149)*Real.log (165/16)
def floorRatio : ℝ := (990/149)/(990/149-17409/3200)
def floorAge : ℝ := (5/149)*Real.log floorRatio

theorem reachSix_positive : 0 < reachSix := by
  exact mul_pos (by norm_num) (Real.log_pos (by norm_num : (1:ℝ) < 165/16))

theorem lowerW_at_six : lowerW reachSix = 6 := by
  unfold lowerW reachSix
  rw [show -(149/5:ℝ)*((5/149)*Real.log (165/16)) = -Real.log (165/16) by ring,
    Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ) < 165/16)]
  norm_num

theorem reachSix_before : reachSix < 79/1000 := by
  have hh := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 11771/5000) 8
  norm_num [Finset.sum_range_succ] at hh
  have he : (165/16:ℝ) < Real.exp (11771/5000) := by linarith
  have hl := (Real.log_lt_iff_lt_exp (by norm_num : (0:ℝ) < 165/16)).mpr he
  unfold reachSix
  linarith

theorem floorRatio_positive : 0 < floorRatio := by norm_num [floorRatio]
theorem floorAge_positive : 0 < floorAge := by
  exact mul_pos (by norm_num) (Real.log_pos (by norm_num [floorRatio]))

theorem lowerW_at_floor : lowerW floorAge = 17409/3200 := by
  unfold lowerW floorAge
  rw [show -(149/5:ℝ)*((5/149)*Real.log floorRatio) = -Real.log floorRatio by ring,
    Real.exp_neg,Real.exp_log floorRatio_positive]
  norm_num [floorRatio]

theorem floorAge_before : floorAge < 58/1000 := by
  have hh := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 4321/2500) 6
  norm_num [Finset.sum_range_succ] at hh
  have he : floorRatio < Real.exp (4321/2500) := by
    norm_num [floorRatio]
    linarith
  have hl := (Real.log_lt_iff_lt_exp floorRatio_positive).mpr he
  unfold floorAge
  linarith

/-- The printed exponential certificate is attained by both writers on
the complete learner, strictly before its pure-decay acquisition allowance. -/
theorem floor_certificate (eps : ℝ) {t : ℝ} (ht : floorAge ≤ t) (i : Fin 2) :
    1/5 ≤ target eps i t := by
  have ht0 : 0 ≤ t := floorAge_positive.le.trans ht
  have hw : 17409/3200 ≤ lowerW t := by
    rw [← lowerW_at_floor]
    exact lowerW_strictMono.monotone ht
  have hh := target_floor eps ht0 i
  have hl := le_max_left ((32/829)*lowerW t-1/100) 0
  linarith

theorem six_certificate (eps : ℝ) {t : ℝ} (ht : reachSix ≤ t) (i j : Fin 2) :
    6 ≤ w eps i j t := by
  have hw := w_lower_global eps (reachSix_positive.le.trans ht) i j
  have hl := lowerW_strictMono.monotone ht
  rw [lowerW_at_six] at hl
  exact hl.trans hw

end
end MindFormal.A695LearningValue.Helpful
