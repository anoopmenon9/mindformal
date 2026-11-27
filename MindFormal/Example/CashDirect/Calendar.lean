import MindFormal.Example.CashDirect.Mind
import MindFormal.Run.CashDirect.World

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.CashDirect
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

/-- One independently specified duration code, shared by all amounts.
Its scale and rational amount curve are fixed before any native answer. -/
def amountTime (m : ℝ) : ℝ := Real.log (localRead (queryAmount 1)/localRead m)

def queryMoney (j : Fin 3) : ℝ :=
  if j = 0 then queryAmount 1 else if j = 1 then queryAmount 0 else meanAmount

def queryStart (j : Fin 3) : ℝ := amountTime (queryMoney j)

def referenceValue (i : Content) (b : Fin 2) (t : ℝ) : ℝ :=
  if b = 0 then (if i = 0 then 1/5 else if i = 1 then
    localRead (queryAmount 1)*Real.exp (-t) else 0) else 0

theorem amount_time_read {m : ℝ} (hm : 0 ≤ m) :
    localRead (queryAmount 1)*Real.exp (-amountTime m) = localRead m := by
  have h0 : 0 < localRead m := by
    unfold localRead baseline scale amountRead
    positivity
  have hh : 0 < localRead (queryAmount 1) := by
    norm_num [localRead, baseline, scale, amountRead, queryAmount]
  rw [amountTime, Real.exp_neg, Real.exp_log (div_pos hh h0)]
  field_simp

theorem reference_query_read (j : Fin 3) :
    referenceValue 1 0 (queryStart j) = localRead (queryMoney j) := by
  simp only [referenceValue, ↓reduceIte, queryStart]
  apply amount_time_read
  fin_cases j <;> norm_num [queryMoney, queryAmount, meanAmount]

theorem start_zero : queryStart 0 = 0 := by
  norm_num [queryStart, queryMoney, amountTime, localRead, queryAmount, baseline, scale, amountRead]

theorem calendar_gaps :
    1/50 < queryStart 1 ∧ queryStart 1+1/50 < queryStart 2 ∧
    queryStart 2 < 27/200 := by
  have h1 := Real.one_sub_inv_le_log_of_pos
    (by norm_num : (0:ℝ) < (8119/39550)/(724/3675))
  have h2 := Real.one_sub_inv_le_log_of_pos
    (by norm_num : (0:ℝ) < (724/3675)/(9/50))
  have hs : queryStart 2-queryStart 1 = Real.log ((724/3675 : ℝ)/(9/50)) := by
    norm_num [queryStart, queryMoney, amountTime, queryAmount,
      localRead, baseline, scale, amountRead, meanAmount]
    rw [← Real.log_div (by norm_num : (8119/7119:ℝ) ≠ 0)
      (by norm_num : (170499/163624:ℝ) ≠ 0)]
    congr 1
    norm_num
  have he := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 27/200) 3
  norm_num [Finset.sum_range_succ] at he
  refine ⟨?_,?_,?_⟩
  · norm_num [queryStart, queryMoney, amountTime, queryAmount, localRead,
      baseline, scale, amountRead] at ⊢
    norm_num at h1
    linarith
  · norm_num at h2
    linarith [hs]
  · norm_num [queryStart, queryMoney, amountTime, meanAmount, localRead,
      baseline, scale, amountRead, queryAmount]
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by linarith)

/-- Queries share the same physical commands. Only the final prompt changes
their supports. Inter-query silence lets the existing activities relax. -/
def fullSupport (changed : Bool) (i : Content) : ℝ :=
  if hi : i.val < 3 then support changed ⟨i.val,hi⟩ else 0

theorem full_support_pool (changed : Bool) : pool (1/5) (fullSupport changed) = 1 := by
  cases changed <;> norm_num [pool, fullSupport, support, Fin.sum_univ_succ]

theorem full_support_residual :
    (1/5:ℝ)+fullSupport true 2+fullSupport true 3 = 41/100 := by
  norm_num [fullSupport, support]

theorem full_support_targets (changed : Bool) (i : Fin 2) :
    normalizedTarget (1/5) (1/10) (fullSupport changed) (i.castAdd 2) = target changed i := by
  cases changed <;> fin_cases i <;>
    norm_num [normalizedTarget, full_support_pool, fullSupport, support, target]

def presentation (changed : Bool) (t : ℝ) (i : Content) : ℝ :=
  if ∃ j : Fin 3, t ∈ Ioc (queryStart j) (queryStart j+queryLength) then
    fullSupport (changed && decide (queryStart 2 ≤ t)) i else 0

theorem presentation_measurable (changed : Bool) : Measurable (presentation changed) := by
  classical
  apply Measurable.of_eval
  intro i
  have hquery : MeasurableSet {t : ℝ | ∃ j : Fin 3,
      t ∈ Ioc (queryStart j) (queryStart j+queryLength)} := by
    simp only [ofPred_exists]
    exact MeasurableSet.iUnion fun _ ↦ measurableSet_Ioc
  have hs : Measurable (fun t : ℝ ↦ fullSupport (changed && decide (queryStart 2 ≤ t)) i) := by
    cases changed
    · simp
    · have hm : Measurable (fun t : ℝ ↦ if queryStart 2 ≤ t then
          fullSupport true i else fullSupport false i) :=
        Measurable.ite (measurableSet_Ici : MeasurableSet (Ici (queryStart 2)))
        (measurable_const : Measurable (fun _ : ℝ ↦ fullSupport true i))
        (measurable_const : Measurable (fun _ : ℝ ↦ fullSupport false i))
      convert hm using 1
      ext t
      by_cases ht : queryStart 2 ≤ t <;> simp [ht]
  exact Measurable.ite hquery hs measurable_const

theorem presentation_bounds (changed : Bool) (t : ℝ) (i : Content) :
    0 ≤ presentation changed t i ∧ presentation changed t i ≤ 1 := by
  unfold presentation
  split_ifs
  · generalize (changed && decide (queryStart 2 ≤ t)) = b
    cases b <;> fin_cases i <;> norm_num [fullSupport, support]
  · norm_num

variable {Ω : Type*} [MeasurableSpace Ω]

def world (G : EquationGround Ω Coord) (changed : Bool) : ConstructedWorld mind G :=
  feedbackWorld mind G rfl (presentation changed) (presentation_measurable changed)
    horizon small 1 0 1 2
    (by norm_num [small]) (by norm_num) (presentation_bounds changed)

/-- The horizon includes all three native answers and their strict-past
returned input. The same original ground and literal preparation serve both prompts. -/
def experiment (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (changed : Bool) : StateExperiment Ω 4 2 Unit Unit Coord where
  mind := mind
  admission := admitted
  ground := G
  completed := hG
  world := world G changed
  start := ⟨fun _ ↦ start, measurable_const⟩
  start_sq := by let := G.probability; exact memLp_const _
  horizon := horizon
  radius := 10
  radius_pos := by norm_num
  inputBound := 2
  allow := fun _ _ ↦ allowance
  allow_pos := fun _ _ _ ↦ by norm_num [allowance]
  bound := fun _ ↦ epsilon
  bound_pos := fun _ ↦ epsilon_pos
  amp_bound := by
    intro c z _ _ _
    change (∑ j, (epsilon*(data.loading c j : ℝ))^2) ≤ epsilon^2
    rcases c with c | (c | (c | c))
    · have he (j : Coord) :
          (epsilon*(data.loading (.inl c) j : ℝ))^2 =
            if j = .inl c then epsilon^2 else 0 := by
        by_cases hj : j = .inl c <;> simp [data, hj]
      simp only [he]
      simp
    · have he (j : Coord) :
          (epsilon*(data.loading (.inr (.inl c)) j : ℝ))^2 =
            if j = .inr (.inl c) then epsilon^2 else 0 := by
        by_cases hj : j = .inr (.inl c) <;> simp [data, hj]
      simp only [he]
      simp
    · have he (j : Coord) :
          (epsilon*(data.loading (.inr (.inr (.inl c))) j : ℝ))^2 =
            if j = .inr (.inr (.inl c)) then epsilon^2 else 0 := by
        by_cases hj : j = .inr (.inr (.inl c)) <;> simp [data, hj]
      simp only [he]
      simp
    · norm_num [data, sq_nonneg]

theorem complete_horizon : queryStart 2+queryLength+1/1000 < (horizon:ℝ) := by
  have h := calendar_gaps.2.2
  norm_num [horizon, queryLength]
  linarith

end
end MindFormal.CashDirect
