import MindFormal.Tools.A617Choice.UniformReset

set_option linter.style.header false

namespace MindFormal.A617Choice.Training
noncomputable section
open Matrix Finset A617Judgment.Episodes
open scoped BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

omit [DecidableEq I] [Nonempty I] in
theorem mean_mul (a : ℝ) (f : I → ℝ) : mean (fun i ↦ a * f i) = a * mean f := by
  simp only [mean,  ← Finset.mul_sum]
  ring

def filterF (q ν rate : ℝ) : ℝ := rate * ν / ((rate + q) * (ν + q))
def filterG (q ν rate : ℝ) : ℝ := filterF q ν rate * (rate + ν + q) / (rate + ν)

/-- The cue/trace coefficient is computed from the two actual resolvents.
The outcome function is primitive delivered data, not an acquired bank. -/
theorem reset_average_r {q ν rate A : ℝ} (hq : 0 ≤ q) (hν : 0 < ν) (hrate : 0 < rate)
    (i : I) (f : I → ℝ) :
    Quadratic.average (resetGenerator q hq) (fun _ ↦ 1 / (Fintype.card I : ℝ)) ν rate A
      (Quadratic.rPolynomial i f) =
      A / (Fintype.card I : ℝ) * (mean f + filterF q ν rate * (f i - mean f)) := by
  rw [Quadratic.average_rPolynomial, reset_rateSolution hq hν,
    reset_rateSolution hq hrate]
  have hm : mean (rate • resetSolution q rate f) = mean f := by
    change mean (fun j ↦ rate * resetSolution q rate f j) = _
    rw [mean_mul, resetSolution_mean, mul_div_cancel₀ _ hrate.ne']
  simp only [resetSolution, hm, Pi.smul_apply, smul_eq_mul]
  unfold filterF
  field_simp [hν.ne', hrate.ne', ne_of_gt (add_pos_of_pos_of_nonneg hν hq),
    ne_of_gt (add_pos_of_pos_of_nonneg hrate hq)]
  ring

theorem reset_crossMoment {q ν rate A : ℝ} (hq : 0 ≤ q) (hν : 0 < ν) (hrate : 0 < rate)
    (i j : I) :
    crossMoment (resetGenerator q hq) (fun _ ↦ 1 / (Fintype.card I : ℝ)) ν rate A i j =
      A / (Fintype.card I : ℝ) *
        (filterF q ν rate * (if i = j then 1 else 0) + (1 - filterF q ν rate) / (Fintype.card I
          : ℝ)) := by
  rw [ ← Quadratic.average_r_indicator_cross _ _ hν hrate, reset_average_r hq hν hrate]
  simp only [mean_single, Pi.single_apply]
  by_cases hij : i = j <;> simp only [hij, ite_true, ite_false, mul_one, mul_zero] <;> ring

theorem reset_activityMoment {q ν A : ℝ} (hq : 0 ≤ q) (hν : 0 < ν) (i j : I) :
    activityMoment (resetGenerator q hq) (fun _ ↦ 1 / (Fintype.card I : ℝ)) ν A i j =
      A ^ 2 / (Fintype.card I : ℝ) *
        (ν / (ν + q) * (if i = j then 1 else 0) + (1 - ν / (ν + q)) / (Fintype.card I : ℝ)) := by
  unfold activityMoment
  rw [reset_resolvent hq hν, reset_resolvent hq hν]
  have hd : ν + q ≠ 0 := ne_of_gt (add_pos_of_pos_of_nonneg hν hq)
  by_cases hij : i = j <;> simp [hij, eq_comm] <;> field_simp [hd] <;> ring

theorem reset_traceMoment {q ν rate A : ℝ} (hq : 0 ≤ q) (hν : 0 < ν) (hrate : 0 < rate)
    (i j : I) :
    traceMoment (resetGenerator q hq) (fun _ ↦ 1 / (Fintype.card I : ℝ)) ν rate A i j =
      A ^ 2 / (Fintype.card I : ℝ) *
        (filterG q ν rate * (if i = j then 1 else 0) + (1 - filterG q ν rate) / (Fintype.card I
          : ℝ)) := by
  unfold traceMoment
  rw [reset_activityMoment hq hν, reset_crossMoment hq hν hrate]
  unfold filterG filterF
  by_cases hij : i = j <;> simp [hij] <;>
    field_simp [ne_of_gt (add_pos hrate hν),
      ne_of_gt (add_pos_of_pos_of_nonneg hν hq),
      ne_of_gt (add_pos_of_pos_of_nonneg hrate hq)] <;> ring

/-- Both second moments in RT1.9 agree for this reversible reference.
This says nothing about centering an actual native innovation. -/
theorem reset_second_moments {q ν rate A : ℝ} (hq : 0 ≤ q) (hν : 0 < ν) (hrate : 0 < rate)
    (i j : I) :
    Quadratic.average (resetGenerator q hq) (fun _ ↦ 1 / (Fintype.card I : ℝ)) ν rate A
      (Quadratic.rxPolynomial i j 1) =
        A ^ 2 / (Fintype.card I : ℝ) *
          (filterG q ν rate * (if i = j then 1 else 0) + (1 - filterG q ν rate) / (Fintype.card
            I : ℝ)) ∧
    Quadratic.average (resetGenerator q hq) (fun _ ↦ 1 / (Fintype.card I : ℝ)) ν rate A
      (Quadratic.rrPolynomial i j 1) =
        A ^ 2 / (Fintype.card I : ℝ) *
          (filterG q ν rate * (if i = j then 1 else 0) + (1 - filterG q ν rate) / (Fintype.card
            I : ℝ)) := by
  constructor
  · rw [Quadratic.average_rx _ _ (reset_stationary q hq) hν hrate,
      reset_traceMoment hq hν hrate]
  · rw [Quadratic.average_rr _ _ (reset_stationary q hq) hν hrate,
      reset_traceMoment hq hν hrate, reset_traceMoment hq hν hrate]
    by_cases hij : i = j <;> simp [hij, eq_comm]

/-- The trace-derivative product vanishes only in the computed reference
coefficients; the native TD writer retains it. -/
theorem reset_trace_derivative {q ν rate A : ℝ} (hq : 0 ≤ q) (hν : 0 < ν) (hrate : 0 < rate)
    (i j : I) :
    rate * (Quadratic.average (resetGenerator q hq) (fun _ ↦ 1 / (Fintype.card I : ℝ)) ν rate A
      (Quadratic.rxPolynomial i j 1) -
      Quadratic.average (resetGenerator q hq) (fun _ ↦ 1 / (Fintype.card I : ℝ)) ν rate A
        (Quadratic.rrPolynomial i j 1)) = 0 := by
  rw [(reset_second_moments hq hν hrate i j).1,
    (reset_second_moments hq hν hrate i j).2, sub_self, mul_zero]

end
end MindFormal.A617Choice.Training
