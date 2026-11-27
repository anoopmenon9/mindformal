import MindFormal.Example.InspectionTiming.Streams
import MindFormal.Run.SupportRecords

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

/-! The displayed stream is derived from the original native records,
including the strict-past endpoint and the action-dependent return. -/
namespace MindFormal.InspectionTiming
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω]
variable (B : EquationGround Ω Coord) (hB : CompletedEquationGround B)
  (sequential : Bool) (ω : Ω)
local notation "E" => experiment B hB sequential
local notation "G" => StateExperiment.supportHistory (experiment B hB sequential) ω

theorem input_from_record (hω : (E).own.data.toPhysicalNoiseData.Good ω)
    (H : ℝ≥0) (t : ℝ) (ht : t ∈ Icc 0 (H : ℝ)) :
    (G).input t = received sequential (t,actionPast t
      (((G).toFinite H).coupledHistory false).val) := by
  rw [physicalGlobal_input_eq G H t ht]
  unfold PhysicalWorld.input
  rw [max_eq_left ht.1]
  change (if (E).own.data.toPhysicalNoiseData.Good ω then _ else 0) = _
  rw [ite_eq_left hω]
  rfl

theorem input_before_first (hω : (E).own.data.toPhysicalNoiseData.Good ω)
    (H : ℝ≥0) (t : ℝ) (ht : t ∈ Icc 0 (H : ℝ))
    (hbefore : ∀ s i, (((G).native H false).search 0).event = some (s,i) → t ≤ s) :
    (G).input t = presentation sequential t := by
  rw [input_from_record B hB sequential ω hω H t ht]
  have hh := (E).support_record_eq H false 0 ω
  cases he : (((G).native H false).search 0).event with
  | none =>
    rw [he] at hh
    change (((G).toFinite H).coupledHistory false).val.val 0 = emptyActionSlot (Fin 4) at hh
    simp [received,actionPast,hh,emptyActionSlot]
  | some p =>
    rw [he] at hh
    change (((G).toFinite H).coupledHistory false).val.val 0 = (p.1,Sum.inl p.2) at hh
    have hpt := hbefore p.1 p.2 he
    simp [received,actionPast,hh,not_lt.mpr hpt,emptyActionSlot]

theorem input_after_first (hω : (E).own.data.toPhysicalNoiseData.Good ω)
    (H : ℝ≥0) (t : ℝ) (ht : t ∈ Icc 0 (H : ℝ)) {s : ℝ} {i : Fin 4}
    (he : (((G).native H false).search 0).event = some (s,i)) (hst : s < t) :
    (G).input t = returnVector (.inl i) := by
  rw [input_from_record B hB sequential ω hω H t ht]
  have hh := (E).support_record_eq H false 0 ω
  rw [he] at hh
  change (((G).toFinite H).coupledHistory false).val.val 0 = (s,Sum.inl i) at hh
  simp [received,actionPast,hh,hst]

end
end MindFormal.InspectionTiming
