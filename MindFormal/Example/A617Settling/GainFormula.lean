import MindFormal.Example.A617Settling.Damping
import MindFormal.Tools.A617Settling.GainDensity
set_option linter.style.header false

/-! The finite-section gain calculation is the complete ST6 gain of both
original residuals, including the trace derivative. -/
namespace MindFormal.A617Settling
noncomputable section
open Set

theorem forecast_formula (s : Physical) :
    presenceRate s.val - presence s.val =
      (activity s.val - 2 * trace s.val - (trace s.val)^2) / (1 + trace s.val)^2 := by
  have hr : 0 ≤ trace s.val := s.property.2 0 ()
  have hn : 1 + trace s.val ≠ 0 := by linarith
  unfold presenceRate presence
  field_simp [hn]
  ring

theorem gainAt_pair (ε : ℝ) (u : Fin 1 → ℝ) (s : Physical) :
    gainAt ε u s.val = gainPair (u 0) (presenceRate s.val - presence s.val)
      (value s.val 0) (value s.val 1) := by
  rw [gainAt_formula,Fin.sum_univ_two]
  unfold gainPair Saturation.ratio
  ring

end
end MindFormal.A617Settling
