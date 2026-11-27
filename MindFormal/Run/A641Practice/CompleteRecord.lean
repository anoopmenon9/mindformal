import MindFormal.Run.PhysicalGlobalEquations
import MindFormal.Tools.A641Practice.RecordCoupling

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
noncomputable section
open Set
open scoped NNReal
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- Complete finite physical and carrier record, including the actual
returned input, focus pulse and both native timed calendars. -/
abbrev CompleteFiniteRecord (N n : ℕ) (T Λ : Type*) (H : ℝ≥0) :=
  ((Icc (0:ℝ) (H:ℝ)) → MindState (Fin N) n T Λ × ((Fin N → ℝ) × (Fin N → ℝ))) ×
    (Bool → FiniteActionHistory (Fin N))

def completeFiniteRecord (G : PhysicalGlobalData N n T Λ) (H : ℝ≥0) : CompleteFiniteRecord N n T Λ H :=
  (fun t ↦ (G.state t,G.input t,G.pulse t),fun c ↦ ((G.toFinite H).coupledHistory c).val)

end
end MindFormal.A641Practice
