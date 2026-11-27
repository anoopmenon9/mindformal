import MindFormal.Tools.A881RecallReports.Deadline

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A881RecallReports
noncomputable section
open Set MeasureTheory

def appropriateSlot {N : ℕ} (i : Fin N) (s H : ℝ) (p : ℝ × (Fin N ⊕ Unit)) : ℝ :=
  if p.2 = Sum.inl i ∧ s ≤ p.1 then slotDeadline s H p else H - s

theorem appropriateSlot_measurable {N : ℕ} (i : Fin N) (s H : ℝ) :
    Measurable (appropriateSlot i s H) := by
  have hm : MeasurableSet {p : Fin N ⊕ Unit | p = Sum.inl i} := by
    rw [measurableSet_sum_iff]
    constructor <;> simp
  exact Measurable.ite ((hm.preimage measurable_snd).inter
    (measurableSet_le measurable_const measurable_fst)) (slotDeadline_measurable s H) measurable_const

theorem appropriateSlot_bounds {N : ℕ} (i : Fin N) {s H : ℝ} (hs : s ≤ H)
    (p : ℝ × (Fin N ⊕ Unit)) : appropriateSlot i s H p ∈ Icc 0 (H - s) := by
  unfold appropriateSlot
  split
  · exact slotDeadline_bounds hs p
  · exact ⟨sub_nonneg.mpr hs, le_rfl⟩

theorem appropriateSlot_event {N : ℕ} {s H t : ℝ} (i : Fin N) (hs : s ≤ t) (ht : t ≤ H) :
    appropriateSlot i s H (t, Sum.inl i) = t - s := by
  rw [appropriateSlot, ite_eq_left ⟨rfl, hs⟩, slotDeadline_event i hs ht]

end
end MindFormal.A881RecallReports
