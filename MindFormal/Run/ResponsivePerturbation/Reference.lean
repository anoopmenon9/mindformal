import MindFormal.Run.ReferenceConvolution
import MindFormal.Run.PhysicalGlobalNative
import MindFormal.Run.PhysicalGlobalEquations

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

/-! Existing reference objects made from the existing native coupled solver.
The input is recomputed from the reference's own actions. -/
namespace MindFormal.ResponsivePerturbation
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- Zero additive driver is a deterministic comparison of an admitted drift,
not an admitted mind with its required innovations removed. -/
def reference (R : PhysicalGlobalData N n T Λ) (hzero : R.driver = 0) (H : ℝ≥0) :
    LearningReference R.data H := by
  let D := R.toFinite H
  let h := D.coupledHistory
  have hz : D.driver = 0 := by
    ext t c
    change R.driver ⟨t,t.property.1⟩ c = 0
    rw [hzero]; rfl
  refine {
    start := R.start
    input := D.world.input (h false).val
    mode := historyPulse (D.pause true) (h true).val
    input_measurable := D.world.measurable _ (h false).property
    mode_measurable := historyPulse_measurable _ _
    input_nonnegative := ?_
    mode_binary := fun t _ i ↦ historyPulse_binary _ _ t i
    path := D.response h
    physical := (physical_response_spec D h).2.1
    integrable := (physical_response_spec D h).2.2.choose
    equation := ?_ }
  · intro t ht
    simpa only [PhysicalWorld.input,max_eq_left ht.1] using
      D.world.nonnegative _ (h false).property t ht
  · convert (physical_response_spec D h).2.2.choose_spec using 1
    congr 1
    exact hz.symm

/-- Its entire state is the zero-driver native solution on the chosen horizon. -/
theorem reference_state (R : PhysicalGlobalData N n T Λ) (hzero : R.driver = 0)
    (H : ℝ≥0) (t : ℝ) (ht : t ∈ Icc (0:ℝ) H) :
    (reference R hzero H).path.IccExtend H.property t = R.state t := by
  rw [physicalGlobal_state_eq R H t ht]
  rfl

/-- The reference's native focus and action-returned input are exactly the
ones used in its verified complete equation, not externally selected schedules. -/
theorem reference_input_mode (R : PhysicalGlobalData N n T Λ) (hzero : R.driver = 0)
    (H : ℝ≥0) (t : ℝ) (ht : t ∈ Icc (0:ℝ) H) :
    (reference R hzero H).input t = R.input t ∧
    (reference R hzero H).mode t = R.pulse t := by
  constructor
  · exact (physicalGlobal_input_eq R H t ht).symm
  · funext i
    exact (physicalGlobal_pulse_eq R H t ht i).symm

/-- The retained strict-past slot of the reference is its own native event. -/
theorem history_slot (R : PhysicalGlobalData N n T Λ) (H : ℝ≥0) (c : Bool) (k : ℕ) :
    ((R.toFinite H).coupledHistory c).val.val k =
      ((R.native H c).search k).event.elim (emptyActionSlot (Fin N))
        (fun p ↦ (p.1,Sum.inl p.2)) := by
  rw [(physical_coupled_solution (R.toFinite H)).2 c]
  change (match R.finiteEvent H c k with
    | none => emptyActionSlot (Fin N) | some p => (p.1,Sum.inl p.2)) = _
  rw [← physicalGlobal_native_event]
  cases he : ((R.native H c).search k).event <;> rfl

end
end MindFormal.ResponsivePerturbation
