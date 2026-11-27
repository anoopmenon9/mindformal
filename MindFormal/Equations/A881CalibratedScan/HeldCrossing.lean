import MindFormal.Tools.A881CalibratedScan.HeldFlatness
import MindFormal.Equations.CompanionAttention.FirstSearchBounds

set_option linter.style.header false

namespace MindFormal.A881CalibratedScan
noncomputable section
open CompanionAttention

theorem held_finite_hit_iff {ν a x b : ℝ} (hν : 0 < ν) (hx : x < b) :
    (∃ t : ℝ, 0 ≤ t ∧ b ≤ referenceActivity ν a x t) ↔ b < a := by
  constructor
  · rintro ⟨t, ht, hh⟩
    by_contra ha
    exact (not_le_of_gt (reference_below_limit hν hx (le_of_not_gt ha) ht)) hh
  · intro ha
    exact ⟨referenceLatency ν a x b, (reference_hit_pos hν hx ha).le,
      (reference_hit_level hν hx ha).ge⟩

/-- Exact first root and the limiting equality's no-finite-hit branch. -/
theorem held_first_root {ν a x b : ℝ} (hν : 0 < ν) (hx : x < b) (ha : b < a) :
    0 < referenceLatency ν a x b ∧
      referenceActivity ν a x (referenceLatency ν a x b) = b ∧
      ∀ t, t < referenceLatency ν a x b → referenceActivity ν a x t < b :=
  ⟨reference_hit_pos hν hx ha, reference_hit_level hν hx ha,
    fun _ ht ↦ reference_before_hit hν hx ha ht⟩

end
end MindFormal.A881CalibratedScan
