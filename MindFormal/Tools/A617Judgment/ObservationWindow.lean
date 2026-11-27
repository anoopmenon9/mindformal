import Mathlib
set_option linter.style.header false

namespace MindFormal.A617Judgment
noncomputable section
open Set MeasureTheory

def observationWindow (R y : ℝ) : ℝ := max (-R) (min R y)

theorem observationWindow_mem {R : ℝ} (hR : 0 ≤ R) (y : ℝ) :
    observationWindow R y ∈ Icc (-R) R := by
  exact ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

theorem observationWindow_eq {R y : ℝ} (hy : y ∈ Icc (-R) R) :
    observationWindow R y=y := by
  rw [observationWindow,min_eq_right hy.2,max_eq_right hy.1]

theorem measurable_observationWindow {Ω : Type*} [MeasurableSpace Ω]
    {Y : Ω → ℝ} (hY : Measurable Y) (R : ℝ) :
    Measurable (fun ω ↦ observationWindow R (Y ω)) :=
  measurable_const.max (measurable_const.min hY)

end
end MindFormal.A617Judgment
