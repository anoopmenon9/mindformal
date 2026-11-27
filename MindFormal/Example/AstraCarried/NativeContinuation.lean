import MindFormal.Example.AstraCarried.NativeFocus
import MindFormal.Run.AstraCarried.Continuation

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.AstraCarried
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ}

/-- Identify the actual full physical solution under the fixed sensory
calendar. Zero focus is derived from the native rule, while its action
records and both clock streams continue to exist on the same run. -/
theorem native_fixed_solution (C : Calendar N) (hn : 1 ≤ n) (P : Parameters)
    {e : ℝ} (he : 0 < e) (G : EquationGround Ω (Sources N n))
    (hG : CompletedEquationGround G) (H : ℝ≥0) (ω : Ω)
    (hg : (C.experiment hn P e he G hG H).own.data.toPhysicalNoiseData.Good ω) :
    let R := (C.experiment hn P e he G hG H).supportHistory ω
    let D := R.toFinite H
    PhysicalFixedSolution H.coe_nonneg D.data C.input (fun _ ↦ 0)
      D.start.val D.driver (D.response D.coupledHistory) := by
  let R := (C.experiment hn P e he G hG H).supportHistory ω
  let D := R.toFinite H
  have hx := physical_response_spec D D.coupledHistory
  apply fixed_solution_congr_on hx
  · intro t ht
    exact (physicalGlobal_input_eq R H t ht).symm.trans
      (received_calendar C hn P e he G hG H ω hg t ht.1)
  · intro t ht
    exact (funext (physicalGlobal_pulse_eq R H t ht)).symm.trans
      (native_focus_zero C hn P he G hG H ω hg t)

/-- Exact native handoff to the probe interval. The start is the actual
full state at the cut, and the driver consists of its own later increments.
No restart of the experiment, bank, trace, value or record is performed. -/
theorem native_continuation (C : Calendar N) (hn : 1 ≤ n) (P : Parameters)
    {e : ℝ} (he : 0 < e) (G : EquationGround Ω (Sources N n))
    (hG : CompletedEquationGround G) (H : ℝ≥0) (ω : Ω)
    (hg : (C.experiment hn P e he G hG H).own.data.toPhysicalNoiseData.Good ω)
    (c : HorizonTime (H : ℝ)) :
    let R := (C.experiment hn P e he G hG H).supportHistory ω
    let D := R.toFinite H
    PhysicalFixedSolution (sub_nonneg.mpr c.2.2) D.data
      (fun t ↦ C.input (c + t)) (fun _ ↦ 0) (R.state c)
      (shiftDriver c D.driver) (shiftPath c (D.response D.coupledHistory)) := by
  let R := (C.experiment hn P e he G hG H).supportHistory ω
  let D := R.toFinite H
  have hs := (native_fixed_solution C hn P he G hG H ω hg).shift c
  have heq : R.state c = D.response D.coupledHistory c := by
    rw [physicalGlobal_state_eq R H c c.2]
    exact Set.IccExtend_val H.coe_nonneg _ c
  change PhysicalFixedSolution (sub_nonneg.mpr c.2.2) D.data
    (fun t ↦ C.input (c + t)) (fun _ ↦ 0) (R.state c)
    (shiftDriver c D.driver) (shiftPath c (D.response D.coupledHistory))
  rw [heq]
  exact hs

end
end MindFormal.AstraCarried
