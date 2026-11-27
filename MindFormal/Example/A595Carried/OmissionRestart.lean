import MindFormal.Example.A595Carried.OmissionIntegral

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A595Carried.Omission
noncomputable section
open Set MeasureTheory

variable {N : ℕ} (P : Parameters) (D : Display N)

theorem reference_field_integrable {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun s ↦ assembledDrift (neutralData N P) (D.input s) 0
      ((reference P D).state s)) volume a b := by
  have hi := (physicalGlobal_drift_integrable (reference P D) b (ha.trans hab)).mono_set (by
    rw [uIcc_of_le hab,uIcc_of_le (ha.trans hab)]
    exact Icc_subset_Icc ha le_rfl)
  apply hi.congr
  intro t ht
  rw [uIoc_of_le hab] at ht
  dsimp only
  rw [reference_input P D (ha.trans ht.1.le),reference_pulse P D t (ha.trans ht.1.le)]
  rfl

theorem reference_restart {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) :
    (reference P D).state (a+t) = (reference P D).state a+
      ∫ s in a..(a+t),assembledDrift (neutralData N P) (D.input s) 0
        ((reference P D).state s) := by
  rw [reference_integral P D (add_nonneg ha ht),reference_integral P D ha]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (reference_field_integrable P D le_rfl ha)
    (reference_field_integrable P D ha (le_add_of_nonneg_right ht))).symm

end
end MindFormal.A595Carried.Omission
