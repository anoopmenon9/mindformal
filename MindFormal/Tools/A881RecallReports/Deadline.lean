import MindFormal.Tools.CompanionAttention.FailureTransfer

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A881RecallReports
noncomputable section
open Set MeasureTheory

def slotDeadline {N : ℕ} (s H : ℝ) (p : ℝ × (Fin N ⊕ Unit)) : ℝ :=
  if p.2 = Sum.inr () then H - s else min (H - s) (max 0 (p.1 - s))

theorem slotDeadline_measurable {N : ℕ} (s H : ℝ) : Measurable (slotDeadline (N := N) s H) := by
  have hm : MeasurableSet {p : Fin N ⊕ Unit | p = Sum.inr ()} := by
    rw [measurableSet_sum_iff]
    constructor <;> simp
  apply Measurable.ite (hm.preimage measurable_snd)
  · exact measurable_const
  · exact measurable_const.min (measurable_const.max (measurable_fst.sub_const s))

theorem slotDeadline_bounds {N : ℕ} {s H : ℝ} (hs : s ≤ H) (p : ℝ × (Fin N ⊕ Unit)) :
    slotDeadline s H p ∈ Icc 0 (H - s) := by
  unfold slotDeadline
  split
  · exact ⟨sub_nonneg.mpr hs, le_rfl⟩
  · exact ⟨le_min (sub_nonneg.mpr hs) (le_max_left _ _), min_le_left _ _⟩

theorem slotDeadline_event {N : ℕ} {s H t : ℝ} (i : Fin N) (hs : s ≤ t) (ht : t ≤ H) :
    slotDeadline s H (t, Sum.inl i) = t - s := by
  simp only [slotDeadline, Sum.inl_ne_inr, ↓reduceIte, max_eq_right (sub_nonneg.mpr hs),
    min_eq_right (sub_le_sub_right ht s)]

end
end MindFormal.A881RecallReports
