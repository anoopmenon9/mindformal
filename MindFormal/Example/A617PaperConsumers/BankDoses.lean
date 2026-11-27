import MindFormal.Example.A617PaperConsumers.BankCalendar
set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Moving.AcquiredBank
noncomputable section
open Set MeasureTheory Page
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

/-- The first-order matrix is computed from every sensed segment, including
old fillers and diagonal entries; it is never an assigned actual weight. -/
def firstOrderMatrix (reverse : Bool) (i j : Fin 32) : ℝ :=
  ∑ k : Fin 12, m * normalizedTarget 1 g (teachingVector reverse k) j *
    ((1 - β) * teachingVector reverse k i + β * normalizedTarget 1 g (teachingVector reverse k) i)

theorem command_ne_cue (reverse : Bool) (k : Fin 12) :
    taughtCommand reverse k ≠ taughtCue k := by
  cases reverse <;> fin_cases k <;> norm_num [taughtCommand, taughtCue]

theorem command_ne_filler (reverse : Bool) (k : Fin 12) :
    taughtCommand reverse k ≠ oldFiller k := by
  cases reverse <;> fin_cases k <;> norm_num [taughtCommand, oldFiller]

theorem cue_ne_filler (k : Fin 12) : taughtCue k ≠ oldFiller k := by
  fin_cases k <;> norm_num [taughtCue, oldFiller]

theorem teaching_vector_expanded (reverse : Bool) (k : Fin 12) (i : Fin 32) :
    teachingVector reverse k i =
      (if i = taughtCommand reverse k then 1 else 0) +
      (if i = taughtCue k then 1 else 0) + (if i = oldFiller k then 1 / 10 else 0) := by
  have h := command_ne_cue reverse k
  unfold teachingVector
  by_cases hc : i = taughtCommand reverse k <;> by_cases hq : i = taughtCue k
  · exact False.elim (h (hc.symm.trans hq))
  · simp [hc, h]
  · simp [hq, Ne.symm h]
  · simp [hc, hq]

theorem teaching_vector_sum (reverse : Bool) (k : Fin 12) :
    (∑ i, teachingVector reverse k i) = 21 / 10 := by
  simp [teaching_vector_expanded, Finset.sum_add_distrib]
  norm_num

theorem teaching_vector_target (reverse : Bool) (k : Fin 12) (i : Fin 32) :
    normalizedTarget 1 g (teachingVector reverse k) i =
      if i = taughtCommand reverse k ∨ i = taughtCue k then 10 / 31 - g
      else if i = oldFiller k then 1 / 31 - g else 0 := by
  have hc := command_ne_filler reverse k
  have hq := cue_ne_filler k
  unfold normalizedTarget pool
  rw [teaching_vector_sum]
  by_cases hi : i = taughtCommand reverse k ∨ i = taughtCue k
  · have hf : i ≠ oldFiller k := by
      intro he
      rcases hi with hi | hi
      · exact hc (hi.symm.trans he)
      · exact hq (hi.symm.trans he)
    norm_num [teachingVector, hi, hf, g, hc, Ne.symm hc, hq, Ne.symm hq]
  · by_cases hf : i = oldFiller k <;> norm_num [teachingVector, hi, hf, g, hc, Ne.symm hc, hq,
      Ne.symm hq]

/-- A finite jump integral is an exact finite arithmetic sum. -/
theorem finite_signal_integral {K : Type*} [Fintype K]
    (cut : K → ℝ) (jump : K → Fin 32 → ℝ) {H : ℝ}
    (hH : 0 ≤ H) (hc : ∀ k, 0 ≤ cut k ∧ cut k < H) (i : Fin 32) :
    (∫ t in (0 : ℝ)..H, stepSignal cut jump t i) =
      ∑ k, (H - cut k) * jump k i := by
  unfold stepSignal
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro k _
    have hh := integral_stepJump_mul (v := jump k i) (hc k).1 hH
      (intervalIntegrable_const (c := (1 : ℝ)))
    simpa only [one_mul, ite_eq_left (hc k).2, intervalIntegral.integral_const,
      smul_eq_mul, mul_one]
      using hh
  · intro k _
    exact stepJump_integrable _ _ _ _

/-- Products on disjoint sensory pulses are the products of that pulse's
values. This includes every blank and both endpoint conventions. -/
theorem teaching_product (reverse : Bool) (t : ℝ) (i j : Fin 32) :
    stepSignal teachingCut (teachingTarget reverse) t j *
      ((1 - β) * stepSignal teachingCut (teachingInput reverse) t i +
        β * stepSignal teachingCut (teachingTarget reverse) t i) =
    stepSignal teachingCut (pulseJump (fun k ↦ fun _ : Fin 32 ↦
      normalizedTarget 1 g (teachingVector reverse k) j *
        ((1 - β) * teachingVector reverse k i +
          β * normalizedTarget 1 g (teachingVector reverse k) i))) t 0 := by
  by_cases h : ∃ k, t ∈ Ioc (teachingStart k) (teachingEnd k)
  · obtain ⟨k, hk⟩ := h
    simp only [teachingCut, teachingTarget, teachingInput]
    rw [pulse_value _ _ _ teaching_order teaching_disjoint hk,
      pulse_value _ _ _ teaching_order teaching_disjoint hk,
      pulse_value _ _ _ teaching_order teaching_disjoint hk]
  · have hn : ∀ k, t ∉ Ioc (teachingStart k) (teachingEnd k) := by simpa using h
    simp only [teachingCut, teachingTarget, teachingInput]
    rw [pulse_zero _ _ _ teaching_order hn, pulse_zero _ _ _ teaching_order hn,
      pulse_zero _ _ _ teaching_order hn]
    simp

/-- Integrating the complete first-order display gives its finite matrix. -/
theorem teaching_first_order (reverse : Bool) (i j : Fin 32) :
    (∫ t in (0 : ℝ)..(ready : ℝ), m *
      stepSignal teachingCut (teachingTarget reverse) t j *
        ((1 - β) * stepSignal teachingCut (teachingInput reverse) t i +
          β * stepSignal teachingCut (teachingTarget reverse) t i)) =
      firstOrderMatrix reverse i j := by
  have he : (fun t ↦ m * stepSignal teachingCut (teachingTarget reverse) t j *
      ((1 - β) * stepSignal teachingCut (teachingInput reverse) t i +
        β * stepSignal teachingCut (teachingTarget reverse) t i)) =
      fun t ↦ m * stepSignal teachingCut (pulseJump (fun k ↦ fun _ : Fin 32 ↦
        normalizedTarget 1 g (teachingVector reverse k) j *
          ((1 - β) * teachingVector reverse k i +
            β * normalizedTarget 1 g (teachingVector reverse k) i))) t 0 := by
    funext t
    rw [ ← teaching_product reverse t i j]
    ring
  rw [he, intervalIntegral.integral_const_mul]
  rw [finite_signal_integral _ _ (by norm_num [ready]) (by
    rintro ⟨k, b⟩
    have hk : (k.val : ℝ) ≤ 11 := by exact_mod_cast (show k.val ≤ 11 by omega)
    cases b <;> dsimp [teachingCut, pulseCut, teachingStart, teachingEnd, ready]
      <;> constructor <;> first | positivity | linarith)]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, pulseCut, pulseJump,
    Bool.false_eq_true, ↓reduceIte, teachingCut, teachingStart, teachingEnd, firstOrderMatrix]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

end
end MindFormal.A617PaperConsumers.Moving.AcquiredBank
