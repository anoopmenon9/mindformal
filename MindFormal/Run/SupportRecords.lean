import MindFormal.Run.SupportHistory
import MindFormal.Run.PhysicalBrownianRun
import MindFormal.Equations.NativeRaceCertificate
set_option linter.style.header false

namespace MindFormal.StateExperiment
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- A retained native clock slot, including its absence marker. Focus is
`true`, output is `false`; neither is an external event calendar. -/
def supportRecord (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0) (c : Bool)
    (k : ℕ) (ω : Ω) : ActionSlot (Fin N) :=
  (((E.supportHistory ω).toFinite H).coupledHistory c).val.val k

/-- Primitive adaptation makes each retained slot known at its deadline. -/
theorem support_record_adapted (E : StateExperiment Ω N n T Λ J)
    (H : ℝ≥0) (c : Bool) (k : ℕ) :
    Measurable[E.ground.filtration H] (E.supportRecord H c k) := by
  have hm := (physicalBrownian_adapted_stopping E.own.data.toPhysicalNoiseData).2.1 H
  exact (measurable_pi_apply k).comp (measurable_subtype_coe.comp
    (measurable_subtype_coe.comp ((measurable_pi_apply c).comp hm)))

/-- Primitive adaptation of the own run makes every retained slot measurable. -/
theorem support_record_measurable (E : StateExperiment Ω N n T Λ J)
    (H : ℝ≥0) (c : Bool) (k : ℕ) : Measurable (E.supportRecord H c k) :=
  (E.support_record_adapted H c k).mono (E.ground.filtration.le H) le_rfl

/-- This measurable record is exactly the event of the original native search. -/
theorem support_record_eq (E : StateExperiment Ω N n T Λ J)
    (H : ℝ≥0) (c : Bool) (k : ℕ) (ω : Ω) :
    E.supportRecord H c k ω = (((E.supportHistory ω).native H c).search k).event.elim
      (emptyActionSlot (Fin N)) (fun p ↦ (p.1, Sum.inl p.2)) := by
  have hh := (physical_coupled_solution ((E.supportHistory ω).toFinite H)).2 c
  unfold supportRecord
  rw [hh]
  change (match (E.supportHistory ω).finiteEvent H c k with
    | none => emptyActionSlot (Fin N)
    | some p => (p.1,Sum.inl p.2)) = _
  rw [← physicalGlobal_native_event]
  cases he : (((E.supportHistory ω).native H c).search k).event <;> rfl

/-- A present retained slot is precisely the corresponding native event.
Absence markers cannot supply a native label. -/
theorem support_record_event_iff (E : StateExperiment Ω N n T Λ J)
    (H : ℝ≥0) (c : Bool) (k : ℕ) (ω : Ω) (t : ℝ) (i : Fin N) :
    E.supportRecord H c k ω = (t, Sum.inl i) ↔
      (((E.supportHistory ω).native H c).search k).event = some (t,i) := by
  rw [E.support_record_eq]
  cases he : (((E.supportHistory ω).native H c).search k).event with
  | none => simp [emptyActionSlot]
  | some p => rcases p with ⟨s,j⟩; simp

/-- Every slot time is at most its prefix deadline; an absent slot has
the canonical time zero. This is derived from native attainment. -/
theorem support_record_time_le (E : StateExperiment Ω N n T Λ J)
    (H : ℝ≥0) (c : Bool) (k : ℕ) (ω : Ω) :
    (E.supportRecord H c k ω).1 ≤ H := by
  rw [E.support_record_eq, physicalGlobal_native_event]
  cases he : (E.supportHistory ω).finiteEvent H c k with
  | none => exact H.coe_nonneg
  | some p =>
    exact ((((E.supportHistory ω).toFinite H).observe
      ((E.supportHistory ω).toFinite H).coupledPath c).search k).attained p.1 p.2 he |>.2.1

end
end MindFormal.StateExperiment
