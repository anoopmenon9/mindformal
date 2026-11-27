import MindFormal.Example.TaskPreparations.References
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! 19.55: separate reward and cost reference learners and their first
criterion crossing. No stochastic time ratio is inferred from this calculation. -/
namespace MindFormal.TaskPreparations
noncomputable section
open Set

def criterionRoot : ℝ := (1/10+Real.sqrt (241/100))/2
def criterionTime (speed : ℝ) : ℝ := -Real.log criterionRoot / speed
def signedForecast (speed t : ℝ) : ℝ :=
  9/10+1/10*Real.exp (-speed*t)-(Real.exp (-speed*t))^2

theorem criterion_root_bounds : 4/5 < criterionRoot ∧ criterionRoot < 17/20 := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 241/100 by norm_num)
  have hn := Real.sqrt_nonneg (241/100 : ℝ)
  constructor <;> unfold criterionRoot <;> nlinarith

theorem criterion_root_equation :
    9/10+1/10*criterionRoot-criterionRoot^2 = (3/10 : ℝ) := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 241/100 by norm_num)
  unfold criterionRoot
  nlinarith

theorem signedForecast_eq (speed t : ℝ) :
    learnerValueRef speed t 1 0-learnerValueRef speed t 1 1 = signedForecast speed t := by
  have he : Real.exp (-2*speed*t) = (Real.exp (-speed*t))^2 := by
    rw [show -2*speed*t = (-speed*t)+(-speed*t) by ring, Real.exp_add]
    ring
  change (1-Real.exp (-2*speed*t))-1/10*(1-Real.exp (-speed*t)) = _
  rw [he]
  unfold signedForecast
  ring

theorem criterion_time_positive {speed : ℝ} (hs : 0 < speed) : 0 < criterionTime speed := by
  have hr : 0 < criterionRoot := by linarith [criterion_root_bounds.1]
  have hr1 : criterionRoot < 1 := by linarith [criterion_root_bounds.2]
  exact div_pos (neg_pos.mpr (Real.log_neg hr hr1)) hs

theorem criterion_exp {speed : ℝ} (hs : 0 < speed) :
    Real.exp (-speed*criterionTime speed) = criterionRoot := by
  have hr : 0 < criterionRoot := by linarith [criterion_root_bounds.1]
  rw [show -speed*criterionTime speed = Real.log criterionRoot by
    unfold criterionTime
    field_simp]
  exact Real.exp_log hr

/-- Equality at the named time and strict nonqualification at every earlier
nonnegative time establish first passage, not just an algebraic root. -/
theorem criterion_first {speed : ℝ} (hs : 0 < speed) :
    signedForecast speed (criterionTime speed) = 3/10 ∧
      ∀ t ∈ Ico (0 : ℝ) (criterionTime speed), signedForecast speed t < 3/10 := by
  refine ⟨?_, ?_⟩
  · simp only [signedForecast, criterion_exp hs]
    exact criterion_root_equation
  · intro t ht
    have hr : 0 < criterionRoot := by linarith [criterion_root_bounds.1]
    have hexp : criterionRoot < Real.exp (-speed*t) := by
      rw [← criterion_exp hs]
      exact Real.exp_lt_exp.mpr (by nlinarith [ht.2])
    have hz : Real.exp (-speed*t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
    have he := criterion_root_equation
    unfold signedForecast
    have hc : 0 < Real.exp (-speed*t)-criterionRoot := sub_pos.mpr hexp
    have hd : 0 < Real.exp (-speed*t)+criterionRoot-1/10 := by
      linarith [criterion_root_bounds.1]
    nlinarith [mul_pos hc hd]

/-- MT18.4.2's exact one-to-ten reference ratio at the separately declared rates. -/
theorem reference_criterion_ratio :
    criterionTime 1 = criterionTime (1/10)/10 := by
  unfold criterionTime
  ring

theorem reference_criterion_pair :
    0 < criterionTime 1 ∧
    signedForecast 1 (criterionTime 1) = 3/10 ∧
    (∀ t ∈ Ico (0 : ℝ) (criterionTime 1), signedForecast 1 t < 3/10) ∧
    0 < criterionTime (1/10) ∧
    signedForecast (1/10) (criterionTime (1/10)) = 3/10 ∧
    (∀ t ∈ Ico (0 : ℝ) (criterionTime (1/10)), signedForecast (1/10) t < 3/10) ∧
    criterionTime 1 = criterionTime (1/10)/10 :=
  ⟨criterion_time_positive (by norm_num), (criterion_first (by norm_num)).1,
    (criterion_first (by norm_num)).2, criterion_time_positive (by norm_num),
    (criterion_first (by norm_num)).1, (criterion_first (by norm_num)).2,
    reference_criterion_ratio⟩

end
end MindFormal.TaskPreparations
