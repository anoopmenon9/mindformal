import MindFormal.Run.A695LearningValue.LearningBounds

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue
noncomputable section
open A595Carried
open scoped BigOperators

/-- The full cue-only target expansion. Errors in the cue's complete
pool are multiplied by the small target numerator; the target's self-link
and the floor offset are both retained. -/
theorem neutral_probe_target (z : MindState (Fin 2) 1 Unit Unit)
    {m C K g E δ u : ℝ} (hm : 0 ≤ m) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hg : 0 ≤ g) (hu : 0 ≤ u ∧ u ≤ 1)
    (hx : ∀ i, 0 ≤ mindActivity z i ∧ mindActivity z i ≤ 2)
    (hcue : |mindActivity z 0 - u| ≤ E) (htarget : mindActivity z 1 ≤ E)
    (hw : ∀ i j, |mindRelation z i j| ≤ K)
    (hlink : |mindRelation z 1 0 - m * C| ≤ δ) :
    |normalizedTarget 1 g (neutralInputs ![1,0] z) 1-m*C*u/2| ≤
      2*δ+m*C*E+K*E+4*m*C*K+g := by
  let a := neutralInputs ![1,0] z 1
  let b := neutralInputs ![1,0] z 0
  have ha : 0 ≤ a := neutral_inputs_nonnegative _ _ _
  have hb : 0 ≤ b := neutral_inputs_nonnegative _ _ _
  have hz : 0 ≤ m*C*u := mul_nonneg (mul_nonneg hm hC) hu.1
  have hδ : 0 ≤ δ := (abs_nonneg _).trans hlink
  have hxabs (i : Fin 2) : |mindActivity z i| ≤ 2 := by
    rw [abs_of_nonneg (hx i).1]
    exact (hx i).2
  have hpred (i : Fin 2) : |∑ j,mindRelation z i j*mindActivity z j| ≤ 4*K := by
    have hh := neutral_prediction_bound z hK
      (by norm_num : (0 : ℝ) ≤ 2) hxabs hw i
    norm_num only [Nat.cast_ofNat] at hh
    nlinarith
  have hab : a ≤ 4*K := by
    change max (0+∑ j,mindRelation z 1 j*mindActivity z j) 0 ≤ _
    rw [zero_add]
    exact max_le ((le_abs_self _).trans (hpred 1)) (by positivity)
  have hbb : |b-1| ≤ 4*K := by
    have hh := abs_max_sub_max_le_abs
      (1+∑ j,mindRelation z 0 j*mindActivity z j) (1 : ℝ) 0
    norm_num only [max_eq_left (by norm_num : (0 : ℝ) ≤ 1),add_sub_cancel_left] at hh
    exact hh.trans (hpred 0)
  have hp : |(∑ j,mindRelation z 1 j*mindActivity z j)-m*C*u| ≤
      2*δ+m*C*E+K*E := by
    have he : (∑ j,mindRelation z 1 j*mindActivity z j)-m*C*u=
        (mindRelation z 1 0-m*C)*mindActivity z 0+
          m*C*(mindActivity z 0-u)+mindRelation z 1 1*mindActivity z 1 := by
      rw [Fin.sum_univ_two]
      ring
    have h1 : |(mindRelation z 1 0-m*C)*mindActivity z 0| ≤ 2*δ := by
      rw [abs_mul]
      nlinarith [mul_le_mul hlink (hxabs 0) (abs_nonneg _) hδ]
    have h2 : |m*C*(mindActivity z 0-u)| ≤ m*C*E := by
      rw [abs_mul,abs_of_nonneg (mul_nonneg hm hC)]
      exact mul_le_mul_of_nonneg_left hcue (mul_nonneg hm hC)
    have h3 : |mindRelation z 1 1*mindActivity z 1| ≤ K*E := by
      rw [abs_mul,abs_of_nonneg (hx 1).1]
      exact mul_le_mul (hw 1 1) htarget (hx 1).1 hK
    rw [he]
    exact (abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)
  have haz : |a-m*C*u| ≤ 2*δ+m*C*E+K*E := by
    have hh := abs_max_sub_max_le_abs (∑ j,mindRelation z 1 j*mindActivity z j) (m*C*u) 0
    rw [max_eq_left hz] at hh
    change |max (0+∑ j,mindRelation z 1 j*mindActivity z j) 0-m*C*u| ≤ _
    rw [zero_add]
    exact hh.trans hp
  have hpool : |pool 1 (neutralInputs ![1,0] z)-2| ≤ 8*K := by
    rw [pool,Fin.sum_univ_two]
    change |1+(b+a)-2| ≤ _
    have he : 1+(b+a)-2=(b-1)+a := by ring
    rw [he]
    exact (abs_add_le _ _).trans (by rw [abs_of_nonneg ha]; linarith)
  have hh := small_numerator_target (J := a)
    (p := pool 1 (neutralInputs ![1,0] z)) (z := m*C*u) (g := g)
    (by rw [pool,Fin.sum_univ_two]; change 1 ≤ 1+(b+a); linarith) hz hg
  have hc : m*C*u*|pool 1 (neutralInputs ![1,0] z)-2|/2 ≤ 4*m*C*K := by
    nlinarith [mul_le_mul_of_nonneg_left hpool hz,
      mul_nonneg (show 0 ≤ 1-u by linarith [hu.2]) (show 0 ≤ 8*m*C*K by positivity)]
  exact hh.trans (by linarith)

end
end MindFormal.A695LearningValue
