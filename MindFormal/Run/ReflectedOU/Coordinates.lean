import MindFormal.Run.PhysicalGlobalEquations
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.ReflectedOU
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- Integrability of the actual assembled coordinate drift on each finite
horizon. This follows from the physical solver and native input/pulse agreement. -/
theorem global_coordinate_integrable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    (R : PhysicalGlobalData N n T Λ) (H : ℝ≥0) (j : CoordinateIndex (Fin N) n T Λ) :
    IntervalIntegrable (fun s ↦ assembledDrift R.data (R.input s) (R.pulse s)
      (R.state s) j) volume 0 H := by
  let D := R.toFinite H
  let f := fun s ↦ assembledDrift D.data (D.world.input (D.coupledHistory false).val s)
    (historyPulse (D.pause true) (D.coupledHistory true).val s)
    ((D.response D.coupledHistory).IccExtend H.coe_nonneg s)
  have hi : IntervalIntegrable f volume 0 H :=
    (physical_response_spec D D.coupledHistory).2.2.choose
  let L : MindState (Fin N) n T Λ →L[ℝ] ℝ := ContinuousLinearMap.proj j
  have hj : IntervalIntegrable (fun s ↦ L (f s)) volume 0 H :=
    ⟨L.integrable_comp hi.1,L.integrable_comp hi.2⟩
  apply hj.congr
  intro s hs
  rw [uIoc_of_le H.coe_nonneg] at hs
  have hst : s ∈ Icc (0 : ℝ) H := ⟨hs.1.le,hs.2⟩
  change f s j = assembledDrift R.data (R.input s) (R.pulse s) (R.state s) j
  rw [physicalGlobal_input_eq R H s hst,physicalGlobal_state_eq R H s hst]
  have hp : R.pulse s = historyPulse (R.pause true) (D.coupledHistory true).val s :=
    funext (physicalGlobal_pulse_eq R H s hst)
  rw [hp]
  rfl

end
end MindFormal.ReflectedOU
