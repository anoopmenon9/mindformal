import MindFormal.Example.A617Choice.TrainingWorld
import MindFormal.Example.A617Choice.TrainingTarget

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Choice.TrainingFamily
noncomputable section
open Set Finset MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {d : ℕ} (P : Parameters d)

theorem train_nonnegative {U : ℝ} (hU : 0 ≤ U) (dose : Fin 2 → Fin d → ℝ)
    (hdose : ∀ b e, 0 ≤ dose b e) (e : Fin d) : 0 ≤ trainInput P U dose e := by
  intro i
  unfold trainInput
  apply add_nonneg
  · split_ifs <;> positivity
  · exact sum_nonneg fun b _ ↦ by
      split_ifs
      · exact mul_nonneg P.dp_pos.le (hdose b e)
      · exact le_rfl

theorem train_rival {U D : ℝ} (dose : Fin 2 → Fin d → ℝ)
    (hdose : ∀ b e, dose b e ≤ D) (e : Fin d) (i : Fin (d + 3))
    (hi : i ≠ e.castAdd 3) :
    trainInput P U dose e i ≤ if i ∈ primarySet d then P.dp * D else 0 := by
  by_cases hp : i ∈ primarySet d
  · have hp' : i = primaryPort d 0 ∨ i = primaryPort d 1 := by
      simpa only [primarySet, Finset.mem_insert, Finset.mem_singleton] using hp
    rcases hp' with rfl|rfl <;> rw [train_input_primary, ite_eq_left (primary_mem d _)]
    all_goals exact mul_le_mul_of_nonneg_left (hdose _ _) P.dp_pos.le
  · have hh (b : Fin 2) : i ≠ primaryPort d b := by
      intro hh
      exact hp (hh ▸ primary_mem d b)
    simp [trainInput, hi, hh, hp]

/-- Every history, including histories changed by native acts, has the
same selected cue input and a return error of at most epsilon_A in each
primary delivery. No successful learning history is assumed. -/
theorem received_train_bounds {U D εA : ℝ} (hA : 0 ≤ εA)
    (dose : Fin 2 → Fin d → ℝ) (hdose : ∀ b e, 0 ≤ dose b e ∧ dose b e ≤ D)
    (e : Fin d) (θ t : ℝ) (h : FiniteActionHistory (Fin (d + 3))) :
    let u := trainInput P U dose e + pulseReturn (primarySet d) εA θ t h
    u (e.castAdd 3) = U ∧
      (∀ i, i ≠ e.castAdd 3 → u i ≤ εA + (if i ∈ primarySet d then P.dp * D else 0)) ∧
      ∀ b, |u (primaryPort d b) / P.dp - dose b e| ≤ εA / P.dp := by
  dsimp only
  constructor
  · simp only [Pi.add_apply, train_input_option, pulseReturn, option_not_primary,
      false_and, ite_false, add_zero]
  constructor
  · intro i hi
    have ht := train_rival P (U := U) dose (fun b e ↦ (hdose b e).2) e i hi
    have ha := (pulseReturn_bounds (primarySet d) hA θ t h).1 i |>.2
    change trainInput P U dose e i + pulseReturn (primarySet d) εA θ t h i ≤ _
    linarith
  · intro b
    change |(trainInput P U dose e (primaryPort d b) +
      pulseReturn (primarySet d) εA θ t h (primaryPort d b)) / P.dp - dose b e| ≤ _
    rw [train_input_primary]
    have heq : (P.dp * dose b e + pulseReturn (primarySet d) εA θ t h (primaryPort d b)) /
        P.dp - dose b e = pulseReturn (primarySet d) εA θ t h (primaryPort d b) / P.dp := by
      field_simp [P.dp_pos.ne']
      ring
    rw [heq, abs_div, abs_of_pos P.dp_pos,
      abs_of_nonneg ((pulseReturn_bounds (primarySet d) hA θ t h).1 _).1]
    exact div_le_div_of_nonneg_right ((pulseReturn_bounds (primarySet d) hA θ t h).1 _).2
      P.dp_pos.le

section World
variable {Ω : Type*} [MeasurableSpace Ω]
variable (G : EquationGround Ω (PageFamily.Coord (d + 3))) (q : ℝ≥0)
  (ρ : Measure (Fin d → Fin d)) [IsProbabilityMeasure ρ] (C : ClockSource G q ρ)

/-- The admitted world's strict-past read is its primitive program plus
the action-triggered sensory return, at every nonnegative time. -/
theorem world_program_return (K : ℕ) (T Lb : ℝ) (hT : 0 < T) (hTK : T < K)
    (initial : Fin d) (train : Fin d → Fin (d + 3) → ℝ) (blank query : Fin (d + 3) → ℝ)
    (ht : ∀ a, 0 ≤ train a) (hb : 0 ≤ blank) (hq : 0 ≤ query)
    (Umax : ℝ) (hUmax : 0 ≤ Umax)
    (hbt : ∀ a, ‖train a‖ ≤ Umax) (hbb : ‖blank‖ ≤ Umax) (hbq : ‖query‖ ≤ Umax)
    {εA : ℝ} (hA : 0 < εA) (ω : Ω) (t : ℝ)
    (h : FiniteActionHistory (Fin (d + 3))) :
    strictPastInput
      (world G q ρ C P K T Lb hT hTK initial train blank query ht hb hq
        Umax hUmax hbt hbb hbq hA).world t h ω =
      program G q ρ C K T Lb initial train blank query ω t +
        pulseReturn (primarySet d) εA (P.base.pause false) t (actionPast t h) := by
  rfl
end World

end
end MindFormal.A617Choice.TrainingFamily
