import MindFormal.Example.InspectionTiming.Streams
import MindFormal.Tools.StepConvolution

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

/-! Paragraph 8's separately held reference, on its declared horizon two.
Targets below are computed from all four presented inputs and the pool floor.
They omit epsilon terms only in this reference, as the source explicitly does. -/
namespace MindFormal.InspectionTiming
noncomputable section
open Set MeasureTheory
open scoped BigOperators
attribute [local instance] Classical.propDecidable

def referenceTarget (sequential : Bool) (t : ℝ) : Fin 4 → ℝ :=
  if sequential then
    if t ≤ 1 then ![3/10,0,0,1/5]
    else if 11/10 ≤ t then ![0,3/10,0,1/5]
    else ![0,0,0,2/5]
  else ![11/90,11/90,11/90,1/15]

theorem reference_target_from_pool (sequential : Bool) {t : ℝ} (ht : t ∈ Icc 0 2)
    (i : Fin 4) : normalizedTarget 1 (1/10) (presentation sequential t) i =
      referenceTarget sequential t i := by
  cases sequential
  · fin_cases i <;> norm_num [referenceTarget,normalizedTarget,pool,presentation,
      Fin.sum_univ_succ]
  · by_cases ht1 : t ≤ 1
    · have ht11 : ¬ 11/10 ≤ t := by linarith [ht.1]
      have ht22 : ¬ 11/5 ≤ t := by linarith
      fin_cases i <;> norm_num [referenceTarget,normalizedTarget,pool,presentation,
        onset,Fin.sum_univ_succ,ht.1,ht1,ht11,ht22]
    · by_cases ht11 : 11/10 ≤ t
      · have ht21 : t ≤ 21/10 := by linarith [ht.2]
        have ht22 : ¬ 11/5 ≤ t := by linarith [ht.2]
        fin_cases i <;> norm_num [referenceTarget,normalizedTarget,pool,presentation,
          onset,Fin.sum_univ_succ,ht.1,ht1,ht11,ht21,ht22]
      · have ht22 : ¬ 11/5 ≤ t := by linarith
        fin_cases i <;> norm_num [referenceTarget,normalizedTarget,pool,presentation,
          onset,Fin.sum_univ_succ,ht.1,ht1,ht11,ht22]

theorem reference_target_bounds (sequential : Bool) (t : ℝ) (i : Fin 4) :
    0 ≤ referenceTarget sequential t i ∧ referenceTarget sequential t i ≤ 1 := by
  cases sequential <;> simp only [referenceTarget,Bool.false_eq_true,↓reduceIte]
  all_goals (try split_ifs) <;> fin_cases i <;> norm_num

theorem reference_integrable (sequential : Bool) (i : Fin 4) (a b : ℝ) :
    IntervalIntegrable (fun t ↦ referenceTarget sequential t i) volume a b := by
  have hm : Measurable (fun t ↦ referenceTarget sequential t i) := by
    cases sequential
    · exact measurable_const
    · change Measurable (fun t : ℝ ↦ (if t ≤ 1 then ![3/10,0,0,1/5]
        else if 11/10 ≤ t then ![0,3/10,0,1/5] else ![0,0,0,2/5]) i)
      simpa only [ite_apply] using (Measurable.ite (measurableSet_Iic (a := (1:ℝ)))
        (measurable_const : Measurable (fun _ : ℝ ↦ (![3/10,0,0,1/5] : Fin 4 → ℝ) i))
        (Measurable.ite (measurableSet_Ici (a := (11/10:ℝ))) measurable_const measurable_const))
  have hbnd : ∀ t, ‖referenceTarget sequential t i‖ ≤ (1:ℝ) := fun t ↦ by
    rw [Real.norm_eq_abs,abs_of_nonneg (reference_target_bounds sequential t i).1]
    exact (reference_target_bounds sequential t i).2
  have hc : IntervalIntegrable (fun _ : ℝ ↦ (1:ℝ)) volume a b := intervalIntegrable_const
  exact ⟨hc.1.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall hbnd),
    hc.2.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall hbnd)⟩

def reference (sequential : Bool) (t : ℝ) (i : Fin 4) : ℝ :=
  expConv 1 0 (fun s ↦ referenceTarget sequential s i) t

theorem reference_nonneg (sequential : Bool) {t : ℝ} (ht : 0 ≤ t) (i : Fin 4) :
    0 ≤ reference sequential t i :=
  (expConv_bounds (by norm_num) ht (by norm_num) (reference_integrable sequential i 0 t)
    (fun s _ ↦ (reference_target_bounds sequential s i).1)
    (fun s _ ↦ (reference_target_bounds sequential s i).2)).1

/-- Constant comparisons are evaluated by the existing exponential-kernel integral. -/
theorem reference_of_constant (sequential : Bool) {t a : ℝ} (ht : 0 ≤ t) (i : Fin 4)
    (h : ∀ s ∈ Icc 0 t, referenceTarget sequential s i = a) :
    reference sequential t i = a*(1-Real.exp (-t)) := by
  rw [reference,expConv_eq]
  simp only [mul_zero,zero_add,one_mul,neg_mul,one_mul]
  rw [intervalIntegral.integral_congr (g := fun s ↦ Real.exp (-(t-s))*a)
    (fun s hs ↦ by rw [uIcc_of_le ht] at hs; rw [h s hs]),
    intervalIntegral.integral_mul_const]
  have hk := expKernel_integral (ν := 1) (by norm_num) t
  simp only [one_mul,neg_mul] at hk
  rw [hk,mul_comm]

theorem reference_constant_upper (sequential : Bool) {t a : ℝ} (ht : 0 ≤ t)
    (ha : 0 ≤ a) (i : Fin 4) (h : ∀ s ∈ Icc 0 t, referenceTarget sequential s i ≤ a) :
    reference sequential t i ≤ a := by
  have hb := expConv_bounds (by norm_num : (0:ℝ)<1) ht (by norm_num : (0:ℝ)≤0)
    (reference_integrable sequential i 0 t)
    (fun s _ ↦ (reference_target_bounds sequential s i).1) h
  simpa only [reference,max_eq_right ha] using hb.2

theorem simultaneous_reference {t : ℝ} (ht : 0 ≤ t) (i : Fin 4) :
    reference false t i = (if i=3 then 1/15 else 11/90)*(1-Real.exp (-t)) := by
  apply reference_of_constant false ht i
  intro s _
  fin_cases i <;> norm_num [referenceTarget]

theorem sequential_early_reference {t : ℝ} (ht : t ∈ Icc 0 1) (i : Fin 4) :
    reference true t i = (![3/10,0,0,1/5] i)*(1-Real.exp (-t)) := by
  apply reference_of_constant true ht.1 i
  intro s hs
  simp [referenceTarget,hs.2.trans ht.2]

/-- The later winner's activity is still zero before its offer. -/
theorem sequential_unoffered {t : ℝ} (ht : t ∈ Icc 0 (11/10)) :
    reference true t 1 = 0 := by
  rw [reference,expConv_eq]
  simp only [mul_zero,zero_add,one_mul]
  apply intervalIntegral.integral_zero_ae
  have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ (11/10:ℝ) := by rw [ae_iff]; simp
  filter_upwards [hne] with s hs hst
  rw [uIoc_of_le ht.1] at hst
  have hlt : ¬ 11/10 ≤ s := by
    have := hst.2.trans ht.2
    exact not_le.mpr (lt_of_le_of_ne this hs)
  simp only [referenceTarget,↓reduceIte,hlt]
  split_ifs <;> norm_num

theorem sequential_winner_lower :
    (3/10)*(1-Real.exp (-(9/10:ℝ))) ≤ reference true 2 1 := by
  have hm := expConv_mono (ν := 1) (x₀ := 0) (x₀' := 0)
    (by norm_num) (by norm_num : (0:ℝ)≤2) le_rfl
    (Page.stepJump_integrable (11/10) (3/10) 0 2)
    (reference_integrable true 1 0 2) (fun s hs ↦ ?_)
  · rw [Page.expConv_stepJump (by norm_num) (by norm_num) (by norm_num)] at hm
    norm_num at hm
    exact hm
  · dsimp [Page.stepJump,referenceTarget]
    split_ifs <;> norm_num at * <;> linarith

/-- Rational enclosures of only the exponentials needed by the certificates. -/
theorem exp_nine_tenths : Real.exp (-(9/10:ℝ)) < 5/12 := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤9/10) 5
  norm_num [Finset.sum_range_succ] at h
  rw [Real.exp_neg]
  rw [inv_eq_one_div,div_lt_iff₀ (Real.exp_pos _)]
  linarith

theorem exp_two : Real.exp (-(2:ℝ)) < 7/50 := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤2) 6
  norm_num [Finset.sum_range_succ] at h
  rw [Real.exp_neg]
  rw [inv_eq_one_div,div_lt_iff₀ (Real.exp_pos _)]
  linarith

theorem reference_scores :
    2/5+1/50 < reference true 2 1 + (utility 1:ℝ) ∧
    2/5+1/200 < reference false 2 2 + (utility 2:ℝ) ∧
    (∀ t ∈ Icc (0:ℝ) 2, ∀ i : Fin 4, i.val<3 → i≠1 →
      reference true t i + (utility i:ℝ) ≤ 2/5-1/50) ∧
    (∀ t ∈ Icc (0:ℝ) 2, ∀ i : Fin 4, i.val<3 → i≠2 →
      reference false t i + (utility i:ℝ) ≤ 2/5-1/200) := by
  refine ⟨?_,?_,?_,?_⟩
  · have h := sequential_winner_lower
    have he := exp_nine_tenths
    norm_num [utility] at *
    linarith
  · rw [simultaneous_reference (by norm_num)]
    have he := exp_two
    norm_num [utility] at *
    linarith
  · intro t ht i hi hne
    fin_cases i
    · have hb := reference_constant_upper true ht.1 (by norm_num : (0:ℝ)≤3/10) 0
        (fun s _ ↦ by simp [referenceTarget]; split_ifs <;> norm_num)
      norm_num [utility] at *
      linarith
    · exact False.elim (hne rfl)
    · have hb := reference_constant_upper true ht.1 (by norm_num : (0:ℝ)≤0) 2
        (fun s _ ↦ by simp [referenceTarget]; split_ifs <;> norm_num)
      norm_num [utility] at *
      linarith
    · norm_num at hi
  · intro t ht i hi hne
    have hb := reference_constant_upper false ht.1 (by norm_num : (0:ℝ)≤11/90) i
      (fun s _ ↦ by fin_cases i <;> norm_num [referenceTarget])
    fin_cases i <;> norm_num [utility] at *
    all_goals linarith

end
end MindFormal.InspectionTiming
