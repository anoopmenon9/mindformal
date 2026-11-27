import MindFormal.Tools.A695GamesRoles.RetainedFilter
import MindFormal.Tools.A695GamesRoles.RetainedCalendar
import MindFormal.Tools.A695GamesRoles.UniformFilter

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A695GamesRoles.RetainedEligibility
noncomputable section
open Set MeasureTheory A617Judgment.Episodes

theorem filtered_constant_error {rate t price : ℝ} (hr : 0 < rate) (ht : 0 ≤ t)
    (arm : Bool) (kappa : ℝ → Fin 2 → ℝ)
    (hi : IntervalIntegrable (fun s ↦ kappa s 0) volume 0 t)
    (hprice : (∫ s in (0:ℝ)..t,|kappa s 0-trainingReward arm|) ≤ price) :
    |filtered rate kappa t 0 0-value arm 3 rate t 0 0| ≤ 6*rate*price := by
  have hh := filter_integral_error hr ht (hi.const_mul 6)
    (show IntervalIntegrable (fun _ : ℝ ↦ 6*trainingReward arm) volume 0 t from intervalIntegrable_const)
    (x := 3)
  have he : expConv rate 3 (fun _ ↦ 6*trainingReward arm) t=value arm 3 rate t 0 0 := by
    rw [expConv_const hr]
    simp only [firstTail,value,ite_true]
    ring
  change |expConv rate 3 (fun s ↦ 6*kappa s 0) t-value arm 3 rate t 0 0| ≤ _
  rw [he] at hh
  have hint : (∫ s in (0:ℝ)..t,|6*kappa s 0-6*trainingReward arm|)=
      6*(∫ s in (0:ℝ)..t,|kappa s 0-trainingReward arm|) := by
    simp_rw [← mul_sub,abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]
    rw [intervalIntegral.integral_const_mul]
  rw [hint] at hh
  exact hh.trans (by nlinarith [mul_le_mul_of_nonneg_left hprice hr.le])

theorem filtered_constant_all {rate t price : ℝ} (hr : 0 < rate) (ht : 0 ≤ t)
    (hp : 0 ≤ price) (arm : Bool) (kappa : ℝ → Fin 2 → ℝ)
    (hi : IntervalIntegrable (fun s ↦ kappa s 0) volume 0 t)
    (hzero : ∀ s,kappa s 1=0)
    (hprice : (∫ s in (0:ℝ)..t,|kappa s 0-trainingReward arm|) ≤ price)
    (i : Fin 7) (b : Fin 2) :
    |filtered rate kappa t i b-value arm 3 rate t i b| ≤ 6*rate*price := by
  have hh := filtered_constant_error hr ht arm kappa hi hprice
  fin_cases i <;> fin_cases b
  · exact hh
  all_goals
    norm_num [filtered,value,filterRate,hzero,expConv]
    positivity

theorem reference_value_bounds {rate t : ℝ} (hr : 0 ≤ rate) (ht : 0 ≤ t)
    (arm : Bool) (i : Fin 7) (b : Fin 2) : value arm 3 rate t i b ∈ Icc (0 : ℝ) 6 := by
  have he : Real.exp (-rate*t) ∈ Icc (0 : ℝ) 1 :=
    ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (by nlinarith)⟩
  simp only [neg_mul] at he
  cases arm <;> fin_cases i <;> fin_cases b <;>
    norm_num [value,trainingReward]; (constructor; all_goals nlinarith [he.1,he.2])

theorem reference_safe_contrast (rate t : ℝ) :
    value false 3 rate t 0 0-value false 3 rate t 1 0=(-1 : ℝ) := by
  norm_num [value,trainingReward]

theorem reference_high_contrast {rate t : ℝ} (hr : 0 < rate)
    (ht : RetainedCalendar.period rate ≤ t) :
    (1/2 : ℝ) ≤ value true 3 rate t 0 0-value true 3 rate t 1 0 := by
  have htime : Real.log 2 ≤ rate*t := by
    have hm := mul_le_mul_of_nonneg_left ht hr.le
    have he : rate*(RetainedCalendar.period rate)=8*rate+Real.log 2 := by
      dsimp [RetainedCalendar.period,RetainedCalendar.duration]
      field_simp
    rw [he] at hm
    linarith
  have hhalf : Real.exp (-rate*t) ≤ (1/2 : ℝ) := by
    calc
      _ ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (by linarith)
      _ = _ := by rw [Real.exp_neg,Real.exp_log (by norm_num : (0 : ℝ) < 2)]; norm_num
  simp only [neg_mul] at hhalf
  norm_num [value,trainingReward]
  linarith

end
end MindFormal.A695GamesRoles.RetainedEligibility
