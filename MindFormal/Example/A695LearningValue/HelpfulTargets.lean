import MindFormal.Example.A695LearningValue.HelpfulAcquisition

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Helpful
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

theorem input_formula (eps t : ℝ) (i : Fin 2) :
    assembledInputs (R eps).data ((R eps).input t) ((R eps).pulse t) ((R eps).state t) i =
      max ((9/16)*(R eps).pulse t i+w eps i 0 t*x eps 0 t+w eps i 1 t*x eps 1 t) 0 := by
  rw [R_input]
  norm_num [assembledInputs,rawInput,R,mind,Holding.withClock,data,
    RationalMind.toInstance,EquationInstance.drift,positivePartTransform,
    oneContentDriftData,Fin.sum_univ_two,x,w]
  congr 1
  ring

/-- The lower bound uses both incoming rows, both diagonals, the full pool,
and the native total pulse budget. It does not freeze any relation. -/
theorem target_lower (eps : ℝ) {t l B : ℝ} (ht : 0 ≤ t) (hl : 0 ≤ l) (hB : 0 ≤ B)
    (hq : (R eps).pulse t 0 + (R eps).pulse t 1 ≤ B)
    (hx : ∀ i, 1 / 5 ≤ x eps i t)
    (hw : ∀ i j, l ≤ w eps i j t ∧ w eps i j t ≤ 11) (i : Fin 2) :
    32*l/(784+45*B)-1/100 ≤ target eps i t := by
  let S := x eps 0 t+x eps 1 t
  let J := assembledInputs (R eps).data ((R eps).input t)
    ((R eps).pulse t) ((R eps).state t)
  have hS : 2/5 ≤ S := by dsimp [S]; linarith [hx 0,hx 1]
  have hSn : 0 ≤ S := by linarith
  have hJn (j : Fin 2) : 0 ≤ J j := (R eps).data.transform.nonneg _
  have hJi (j : Fin 2) :
      J j=(9/16)*(R eps).pulse t j+w eps j 0 t*x eps 0 t+w eps j 1 t*x eps 1 t := by
    rw [show J j = _ from input_formula eps t j,max_eq_left]
    exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) (pulse_bounds eps j ht).1)
      (mul_nonneg (hl.trans (hw j 0).1) (x_nonnegative eps 0 t)))
      (mul_nonneg (hl.trans (hw j 1).1) (x_nonnegative eps 1 t))
  have hlow (j : Fin 2) : l*S ≤ J j := by
    rw [hJi]
    have h0 := mul_le_mul_of_nonneg_right (hw j 0).1 (x_nonnegative eps 0 t)
    have h1 := mul_le_mul_of_nonneg_right (hw j 1).1 (x_nonnegative eps 1 t)
    have hp := (pulse_bounds eps j ht).1
    dsimp [S]
    nlinarith
  have hupp (j : Fin 2) : J j ≤ (9/16)*(R eps).pulse t j+11*S := by
    rw [hJi]
    have h0 := mul_le_mul_of_nonneg_right (hw j 0).2 (x_nonnegative eps 0 t)
    have h1 := mul_le_mul_of_nonneg_right (hw j 1).2 (x_nonnegative eps 1 t)
    dsimp [S]
    linarith
  have hp : 0 < pool 1 J := pool_pos 1 J (by norm_num) hJn
  let Q := 1+(9/16)*B+22*S
  have hQ : 0 < Q := by dsimp [Q]; nlinarith
  have hpool : pool 1 J ≤ Q := by
    dsimp [pool,Q]
    rw [Fin.sum_univ_two]
    linarith [hupp 0,hupp 1]
  have hden : 0 < 784+45*B := by positivity
  have hratio : 32/(784+45*B) ≤ S/Q := by
    apply (div_le_div_iff₀ hden hQ).mpr
    have hh := mul_nonneg (show 0 ≤ 5*S-2 by linarith) (show 0 ≤ 16+9*B by positivity)
    dsimp [Q]
    nlinarith
  have hshare : 32*l/(784+45*B) ≤ J i/pool 1 J := by
    calc
      _ = l*(32/(784+45*B)) := by ring
      _ ≤ l*(S/Q) := mul_le_mul_of_nonneg_left hratio hl
      _ = (l*S)/Q := by ring
      _ ≤ (l*S)/pool 1 J := div_le_div_of_nonneg_left (mul_nonneg hl hSn) hp hpool
      _ ≤ J i/pool 1 J := div_le_div_of_nonneg_right (hlow i) hp.le
  change _ ≤ max (J i/pool 1 J-1/100) 0
  exact (sub_le_sub_right hshare _).trans (le_max_left _ _)

theorem target_lower_during (eps : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hx : ∀ i, 1 / 5 ≤ x eps i t)
    (hw : ∀ i j, 6 ≤ w eps i j t ∧ w eps i j t ≤ 11) (i : Fin 2) :
    18371/82900 ≤ target eps i t := by
  have hq := physical_pulse_budget (R eps) ht
  rw [Fin.sum_univ_two] at hq
  convert target_lower eps ht (by norm_num : (0:ℝ) ≤ 6) (by norm_num : (0:ℝ) ≤ 1)
    hq.2 hx hw i using 1
  norm_num

theorem target_lower_off (eps : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hq : ∀ i, (R eps).pulse t i = 0) (hx : ∀ i, 1 / 5 ≤ x eps i t)
    (hw : ∀ i j, 6 ≤ w eps i j t ∧ w eps i j t ≤ 11) (i : Fin 2) :
    1151/4900 ≤ target eps i t := by
  convert target_lower eps ht (by norm_num : (0:ℝ) ≤ 6) (by norm_num : (0:ℝ) ≤ 0)
    (by rw [hq 0,hq 1]; norm_num) hx hw i using 1
  norm_num

end
end MindFormal.A695LearningValue.Helpful
