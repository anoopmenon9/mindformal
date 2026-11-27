import MindFormal.Example.AstraCarried.CalendarState

set_option linter.style.header false

namespace MindFormal.AstraCarried
noncomputable section
open Set
variable {N : ℕ}

/-- The acquisition comparison retains its actual deterministic trace.
Only the small residual activity is compared with a blank entrance. -/
def blankState (W : RelationBank N) (r : Fin N → ℝ) : CoholdingExample.State N
  | .inl ij => W ij
  | .inr (.inl _) => 0
  | .inr (.inr (.inl _)) => 0
  | .inr (.inr (.inr il)) => r il.1

theorem blankState_physical (W : RelationBank N) (r : Fin N → ℝ)
    (hr : ∀ i, 0 ≤ r i) : PhysicalMindState (blankState W r) :=
  ⟨fun _ ↦ le_rfl, fun i _ ↦ hr i⟩

theorem calendarState_blank_distance (P : Parameters) (x : ℝ → Fin N → ℝ)
    (W : ℝ → RelationBank N) (Z : RelationBank N) {t B : ℝ} (hB : 0 ≤ B)
    (hW : ‖W t - Z‖ ≤ B) (hx : ‖x t‖ ≤ B) :
    ‖calendarState P x W t - blankState Z (calendarTrace P x t)‖ ≤ B := by
  apply (pi_norm_le_iff_of_nonneg hB).mpr
  intro c
  rcases c with ij | (i | (iba | il))
  · exact (norm_le_pi_norm (W t - Z) ij).trans hW
  · simpa [calendarState, blankState] using (norm_le_pi_norm (x t) i).trans hx
  · simpa [calendarState, blankState] using hB
  · simpa [calendarState, blankState] using hB

end
end MindFormal.AstraCarried
