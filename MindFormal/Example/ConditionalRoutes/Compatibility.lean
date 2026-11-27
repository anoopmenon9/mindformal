import MindFormal.Example.ConditionalRoutes.AcquiredDisplay

set_option linter.style.header false
set_option linter.style.longLine false

/-! Compatibility is a property of the constructed worlds for every finite
history. Neither task changes the preparation; the later telling is common. -/
namespace MindFormal.ConditionalRoutes.Acquired
noncomputable section
open Set MeasureTheory PageFamily Page
open scoped NNReal

theorem telling_pulse (negative : Bool) (k : Fin 4) {t : ℝ}
    (ht : t ∈ Ioc (pulseStart k) (pulseEnd k)) :
    display negative t = vector negative k :=
  pulse_value pulseStart pulseEnd (vector negative) pulse_order pulse_disjoint ht

theorem affirmative_telling (negative : Bool) :
    mask negative 1 = {ifWord} ∧ mask negative 2 = {antecedent} ∧
      mask negative 3 = {consequent} := by
  simp [mask]

variable {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω (Coord 11))

theorem common_preparation (negative task : Bool) {t : ℝ} (ht : t ≤ ready)
    (hist : FiniteActionHistory Content) (ω : Ω) :
    strictPastInput (world B negative task).world t hist ω = display negative t := by
  rw [world_read,received_before_deadline _ _ _ _ _ _ _ t
    (ht.trans (by norm_num [deadline,queryLength]))]
  funext i
  simp [presentation,ht]

theorem common_later_world (task : Bool) {t : ℝ} (ht : 1 < t)
    (hist : FiniteActionHistory Content) (ω : Ω) :
    strictPastInput (world B false task).world t hist ω =
      strictPastInput (world B true task).world t hist ω := by
  rw [world_read,world_read]
  funext i
  have hd := congrFun (same_telling ht) i
  simp only [received,presentation]
  split_ifs <;> simp_all

theorem physical_return (negative task : Bool) {t : ℝ} (ht : (deadline : ℝ) < t)
    (hist : FiniteActionHistory Content) (ω : Ω) :
    strictPastInput (world B negative task).world t hist ω feedback =
      parameters.a/3*answerObservation answerStart deadline endorse decline (actionPast t hist) := by
  have hready : (ready : ℝ) < t :=
    (show (ready : ℝ) ≤ deadline by norm_num [deadline,queryLength]).trans_lt ht
  rw [world_read]
  simp [received,presentation,not_le.mpr hready,not_le.mpr ht,ht]

theorem return_horizon : (deadline : ℝ)+queryLength < horizon := by
  norm_num [deadline,ready,queryLength,horizon]

end
end MindFormal.ConditionalRoutes.Acquired
