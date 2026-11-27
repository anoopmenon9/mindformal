import Mathlib
set_option linter.style.header false

namespace MindFormal.RetellingSeparation
noncomputable section
open Set MeasureTheory

def closedWindow (a b t : ℝ) : ℝ := (Icc a b).indicator (fun _ ↦ 1) t

theorem closedWindow_nonnegative (a b t : ℝ) : 0 ≤ closedWindow a b t := by
  unfold closedWindow Set.indicator
  split_ifs <;> norm_num

theorem closedWindow_integrable (a b : ℝ) : Integrable (closedWindow a b) volume :=
  (integrableOn_const (s := Icc a b) (μ := volume) (C := (1 : ℝ))
    (by simp)).integrable_indicator
    measurableSet_Icc

theorem closedWindow_interval (a b c d : ℝ) :
    IntervalIntegrable (closedWindow a b) volume c d :=
  (closedWindow_integrable a b).intervalIntegrable

theorem closedWindow_bill {a b t : ℝ} (hab : a ≤ b) (ht : 0 ≤ t) :
    (∫ u in (0 : ℝ)..t,closedWindow a b u) ≤ b-a := by
  rw [intervalIntegral.integral_of_le ht]
  calc
    _ ≤ ∫ u,closedWindow a b u :=
      setIntegral_le_integral (closedWindow_integrable a b)
        (Filter.Eventually.of_forall (closedWindow_nonnegative a b))
    _ = b-a := by
      change (∫ u,(Icc a b).indicator (fun _ ↦ (1 : ℝ)) u) = b-a
      rw [integral_indicator_const (1 : ℝ) measurableSet_Icc,
        Real.volume_real_Icc_of_le hab,smul_eq_mul,mul_one]

end
end MindFormal.RetellingSeparation
