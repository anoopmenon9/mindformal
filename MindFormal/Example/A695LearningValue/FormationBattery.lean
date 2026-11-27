import MindFormal.Example.A695LearningValue.FormationCharges
import MindFormal.Tools.A695LearningValue.PositiveRadius

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Formation
noncomputable section
open Set MeasureTheory AccessibleOutcome
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem pulse_table (a b : Fin 4) :
    smoothPulse ((a : ℝ)+3) ((b : ℝ)+3) = if a=b then 1 else 0 := by
  by_cases hab : a=b
  · rw [ite_eq_left hab,hab,smoothPulse_center]
  rw [ite_eq_right hab]
  rcases lt_or_gt_of_ne hab with h | h
  · have hn : (a.val : ℝ)+1 ≤ b.val := by
      exact_mod_cast (Nat.succ_le_of_lt h)
    exact smoothPulse_right (by linarith)
  · have hn : (b.val : ℝ)+1 ≤ a.val := by
      exact_mod_cast (Nat.succ_le_of_lt h)
    exact smoothPulse_left (by linarith)

def referenceCharges (a : Fin 4) : Fin 4 → ℝ :=
  if a=0 then ![1/10,1/10,1/5,0]
  else if a=1 then ![1/10,0,1/10,0]
  else if a=2 then ![0,1/10,1/10,0] else ![1/5,1/5,0,0]

set_option maxHeartbeats 800000 in
-- The sixteen coordinate and read-time cases expand the full four-content pool.
theorem base_at_reads (a : Fin 4) (i : Fin 4) :
    baseCharge (input ((a : ℝ)+3)) (state true ((a : ℝ)+3)) i = referenceCharges a i := by
  have h3 := pulse_table 0 a
  have h4 := pulse_table 1 a
  have h5 := pulse_table 2 a
  have h6 := pulse_table 3 a
  have hs : Real.smoothTransition ((a : ℝ)+3)=1 :=
    Real.smoothTransition.one_of_one_le (by have h := Nat.cast_nonneg (α := ℝ) a.val; linarith)
  fin_cases a <;> fin_cases i
  all_goals
    norm_num [baseCharge,input,phase,slot,nextSlot,mindRelation,mindActivity,state,activity,
      link,Fin.sum_univ_four,referenceCharges] at *
  all_goals simp_all
  all_goals norm_num [Real.smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤ 3),
    Real.smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤ 6)]

theorem reference_margin_bounds (pass : Bool) {t : ℝ} (ht : 0 ≤ t) (i : Fin 4) :
    baseCharge (input t) (state pass t) i -
        (11/100)*(1+∑ j, baseCharge (input t) (state pass t) j)-2*epsilon ≤
      margin (input t) (state pass t) i ∧
    margin (input t) (state pass t) i ≤ baseCharge (input t) (state pass t) i -
        (11/100)*(1+∑ j, baseCharge (input t) (state pass t) j)+3*epsilon := by
  have h := reference_charge_bounds pass ht i
  have hlow : (∑ j, baseCharge (input t) (state pass t) j) ≤
      ∑ j, charge (input t) (state pass t) j :=
    Finset.sum_le_sum fun j _ ↦ (reference_charge_bounds pass ht j).1
  have hhigh : (∑ j, charge (input t) (state pass t) j) ≤
      (∑ j, baseCharge (input t) (state pass t) j)+12*epsilon := by
    have hs := Finset.sum_le_sum (s := Finset.univ)
      (fun j _ ↦ (reference_charge_bounds pass ht j).2)
    norm_num [Finset.sum_add_distrib,epsilon] at hs ⊢
    exact hs
  have he : 0 ≤ epsilon := by norm_num [epsilon]
  unfold margin
  constructor <;> linarith [h.1,h.2]

/-- The five complete-pool numerical tests: joint forward, two singleton
failures, and the two return directions after native candidate activity. -/
theorem passing_reference :
    0 < margin (input 3) (state true 3) 2 ∧
      margin (input 4) (state true 4) 2 < 0 ∧
      margin (input 5) (state true 5) 2 < 0 ∧
      0 < margin (input 6) (state true 6) 0 ∧
      0 < margin (input 6) (state true 6) 1 := by
  have hb (a : Fin 4) (i : Fin 4) :=
    reference_margin_bounds true (t := (a : ℝ)+3)
      (by have h := Nat.cast_nonneg (α := ℝ) a.val; linarith) i
  have h0 := hb 0 2
  have h1 := hb 1 2
  have h2 := hb 2 2
  have h3 := hb 3 0
  have h4 := hb 3 1
  simp only [base_at_reads] at h0 h1 h2 h3 h4
  norm_num [referenceCharges,Fin.sum_univ_four,epsilon] at h0 h1 h2 h3 h4
  exact ⟨lt_of_lt_of_le (by norm_num) h0.1,
    lt_of_le_of_lt h1.2 (by norm_num),lt_of_le_of_lt h2.2 (by norm_num),
    lt_of_lt_of_le (by norm_num) h3.1,lt_of_lt_of_le (by norm_num) h4.1⟩

theorem failing_reference {t : ℝ} (ht : 0 ≤ t) :
    margin (input t) (state false t) 2 < 0 := by
  have hb : baseCharge (input t) (state false t) 2=0 := by
    simp [baseCharge,input,mindRelation,state]
  have hpos (j : Fin 4) : 0 ≤ baseCharge (input t) (state false t) j := by
    simpa [baseCharge,mindRelation,state] using (input_bounds t j).1
  have h := (reference_margin_bounds false ht 2).2
  rw [hb] at h
  have hs : 0 ≤ ∑ j, baseCharge (input t) (state false t) j :=
    Finset.sum_nonneg (fun j _ ↦ hpos j)
  norm_num only [epsilon] at h
  linarith

end
end MindFormal.A695LearningValue.Formation
