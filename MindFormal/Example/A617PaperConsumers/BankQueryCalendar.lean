import MindFormal.Example.A617PaperConsumers.BankWorld
set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Moving.AcquiredBank
noncomputable section
open Set MeasureTheory Page
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev QueryCut := (Fin 12 × Bool) ⊕ Unit
def queryCut : QueryCut → ℝ := Sum.elim teachingCut (fun _ ↦ ready)
def queryInput (reverse : Bool) (q : Fin 11) : QueryCut → Fin 32 → ℝ :=
  Sum.elim (teachingInput reverse) (fun _ ↦ queryVector q)
def queryTarget (reverse : Bool) (q : Fin 11) : QueryCut → Fin 32 → ℝ :=
  Sum.elim (teachingTarget reverse) (fun _ ↦ queryActivity q)

theorem query_signal (v : Fin 12 × Bool → Fin 32 → ℝ) (w : Fin 32 → ℝ)
    (t : ℝ) (i : Fin 32) :
    stepSignal queryCut (Sum.elim v (fun _ : Unit ↦ w)) t i =
      stepSignal teachingCut v t i + stepJump ready (w i) t := by
  simp [stepSignal, queryCut, Fintype.sum_sum_type]

theorem teaching_zero_after (reverse : Bool) {t : ℝ} (ht : 23 < t) :
    teachingDisplay reverse t = 0 := by
  change stepSignal (pulseCut teachingStart teachingEnd) (pulseJump (teachingVector reverse)) t = 0
  apply pulse_zero _ _ _ teaching_order
  intro k hk
  have hv : (k.val : ℝ) ≤ 11 := by exact_mod_cast (show k.val ≤ 11 by omega)
  dsimp [teachingEnd] at hk
  linarith [hk.1, hk.2]

theorem teaching_target_zero_after (reverse : Bool) {t : ℝ} (ht : 23 < t) :
    stepSignal teachingCut (teachingTarget reverse) t = 0 := by
  rw [ ← teaching_model, teaching_zero_after reverse ht]
  ext i
  norm_num [normalizedTarget, pool, g]

theorem query_input_formula (reverse : Bool) (q : Fin 11) (t : ℝ) :
    stepSignal queryCut (queryInput reverse q) t =
      if t ≤ ready then teachingDisplay reverse t else queryVector q := by
  ext i
  unfold queryInput
  rw [query_signal]
  by_cases ht : t ≤ ready
  · simp [stepJump, not_lt.mpr ht, ht, teachingDisplay]
  · have hz := congrFun (teaching_zero_after reverse (by
        have : (ready : ℝ) = 24 := rfl
        linarith [lt_of_not_ge ht])) i
    change teachingDisplay reverse t i + stepJump ready (queryVector q i) t = _
    simp [stepJump, lt_of_not_ge ht, ht, hz]

theorem query_target_formula (reverse : Bool) (q : Fin 11) (t : ℝ) :
    stepSignal queryCut (queryTarget reverse q) t =
      if t ≤ ready then stepSignal teachingCut (teachingTarget reverse) t else queryActivity q := by
  ext i
  unfold queryTarget
  rw [query_signal]
  by_cases ht : t ≤ ready
  · simp [stepJump, not_lt.mpr ht, ht]
  · have hz := congrFun (teaching_target_zero_after reverse (by
        have : (ready : ℝ) = 24 := rfl
        linarith [lt_of_not_ge ht])) i
    simp [stepJump, lt_of_not_ge ht, ht, hz]

theorem query_input_bounds (reverse : Bool) (q : Fin 11) (t : ℝ) (i : Fin 32) :
    0 ≤ stepSignal queryCut (queryInput reverse q) t i ∧
    stepSignal queryCut (queryInput reverse q) t i ≤ 1 := by
  rw [query_input_formula]
  split_ifs
  · exact teaching_display_bounds reverse t i
  · unfold queryVector
    split_ifs <;> norm_num

theorem query_model (reverse : Bool) (q : Fin 11) (t : ℝ) :
    normalizedTarget 1 g (stepSignal queryCut (queryInput reverse q) t) =
      stepSignal queryCut (queryTarget reverse q) t := by
  rw [query_input_formula, query_target_formula]
  split_ifs
  · exact teaching_model reverse t
  · exact query_activity_model q

theorem query_cut_nonneg (k : QueryCut) : 0 ≤ queryCut k := by
  cases k with
  | inl k => exact teaching_cut_nonneg k
  | inr k => exact ready.coe_nonneg

theorem query_variation (reverse : Bool) (q : Fin 11) (t : ℝ) :
    jumpVariation queryCut (queryTarget reverse q) t ≤ 25 := by
  have hn : ‖queryActivity q‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
    intro i
    have hh := normalizedTarget_bounds 1 g (queryVector q) i
      (by norm_num) (by norm_num) (by norm_num [g]) (by
        intro j; unfold queryVector; split_ifs <;> norm_num)
    rw [query_activity_model] at hh
    rw [Real.norm_eq_abs, abs_of_nonneg hh.1]
    linarith [show 0 ≤ g by norm_num [g]]
  have he : jumpVariation queryCut (queryTarget reverse q) t =
      jumpVariation teachingCut (teachingTarget reverse) t +
        (if (ready : ℝ) < t then ‖queryActivity q‖ else 0) := by
    simp [jumpVariation, queryCut, queryTarget, Fintype.sum_sum_type]
    rfl
  rw [he]
  split_ifs <;> linarith [teaching_variation reverse t]

theorem query_command_input_zero (reverse : Bool) (r : Fin 6) (q : Fin 11) :
    queryVector q (command reverse r) = 0 := by
  have hn : command reverse r ∉ queryMask q := by
    intro h
    have := query_mask_range q _ h
    have := command_range reverse r
    omega
  simp [queryVector, hn]

theorem query_command_product (reverse : Bool) (q : Fin 11) (t : ℝ)
    (c : Fin 6) (j : Fin 32) :
    stepSignal queryCut (queryTarget reverse q) t j *
      ((1 - β) * stepSignal queryCut (queryInput reverse q) t (command reverse c) +
        β * stepSignal queryCut (queryTarget reverse q) t (command reverse c)) =
    stepSignal teachingCut (teachingTarget reverse) t j *
      ((1 - β) * stepSignal teachingCut (teachingInput reverse) t (command reverse c) +
        β * stepSignal teachingCut (teachingTarget reverse) t (command reverse c)) := by
  rw [query_input_formula, query_target_formula]
  by_cases ht : t ≤ ready
  · simp [ht, teachingDisplay]
  · have hz := teaching_zero_after reverse (by
        have : (ready : ℝ) = 24 := rfl
        linarith [lt_of_not_ge ht])
    have hzt := teaching_target_zero_after reverse (by
        have : (ready : ℝ) = 24 := rfl
        linarith [lt_of_not_ge ht])
    simp only [ht, ↓reduceIte, query_command_zero, query_command_input_zero, hzt, Pi.zero_apply,
      mul_zero, zero_mul, add_zero]

theorem teaching_first_order_after (reverse : Bool) (i j : Fin 32) {t : ℝ}
    (ht : 23 < t) :
    (∫ s in (0 : ℝ)..t, m * stepSignal teachingCut (teachingTarget reverse) s j *
      ((1 - β) * stepSignal teachingCut (teachingInput reverse) s i +
        β * stepSignal teachingCut (teachingTarget reverse) s i)) =
      firstOrderMatrix reverse i j := by
  have he : (fun s ↦ m * stepSignal teachingCut (teachingTarget reverse) s j *
      ((1 - β) * stepSignal teachingCut (teachingInput reverse) s i +
        β * stepSignal teachingCut (teachingTarget reverse) s i)) =
      fun s ↦ m * stepSignal teachingCut (pulseJump (fun k ↦ fun _ : Fin 32 ↦
        normalizedTarget 1 g (teachingVector reverse k) j *
          ((1 - β) * teachingVector reverse k i +
            β * normalizedTarget 1 g (teachingVector reverse k) i))) s 0 := by
    funext s
    rw [ ← teaching_product reverse s i j]
    ring
  rw [he, intervalIntegral.integral_const_mul]
  rw [finite_signal_integral _ _ (by linarith) (by
    rintro ⟨k, b⟩
    have hk : (k.val : ℝ) ≤ 11 := by exact_mod_cast (show k.val ≤ 11 by omega)
    cases b <;> dsimp [teachingCut, pulseCut, teachingStart, teachingEnd]
      <;> constructor <;> first | positivity | linarith)]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, pulseCut, pulseJump,
    Bool.false_eq_true, ↓reduceIte, teachingCut, teachingStart, teachingEnd, firstOrderMatrix]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem query_first_order (reverse : Bool) (q : Fin 11) (c : Fin 6) (j : Fin 32)
    {t : ℝ} (ht : 23 < t) :
    (∫ s in (0 : ℝ)..t, m * stepSignal queryCut (queryTarget reverse q) s j *
      ((1 - β) * stepSignal queryCut (queryInput reverse q) s (command reverse c) +
        β * stepSignal queryCut (queryTarget reverse q) s (command reverse c))) =
      firstOrderMatrix reverse (command reverse c) j := by
  convert teaching_first_order_after reverse (command reverse c) j ht using 1
  apply intervalIntegral.integral_congr
  intro s _
  simpa only [mul_assoc] using congrArg (fun x : ℝ ↦ m * x)
    (query_command_product reverse q s c j)

end
end MindFormal.A617PaperConsumers.Moving.AcquiredBank
