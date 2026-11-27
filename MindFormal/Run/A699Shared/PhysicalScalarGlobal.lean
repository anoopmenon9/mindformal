import MindFormal.Run.PhysicalGlobalEquations
import MindFormal.Run.ScalarTargetComparison
import MindFormal.Tools.A699Shared.ScalarRestriction
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {N n : ℕ} {V Λ : Type*} [Fintype V] [Fintype Λ]

def physicalGlobalTarget (R : PhysicalGlobalData N n V Λ) (i : Fin N) (t : ℝ≥0) : ℝ :=
  normalizedTarget R.data.activity.σ R.data.activity.g
    (assembledInputs R.data (R.input t) (R.pulse t) (R.state t)) i

theorem physicalGlobalActivity_continuous (R : PhysicalGlobalData N n V Λ) (i : Fin N) :
    Continuous fun t : ℝ≥0 ↦ mindActivity (R.state t) i := by
  change Continuous fun t : ℝ≥0 ↦ R.state (t : ℝ) (.inr (.inl i))
  exact (continuous_apply (.inr (.inl i))).comp
    (R.state.continuous.comp NNReal.continuous_coe)

/-- Restricts the fully constructed global physical path to its scalar
native activity equation, with its evaluated full target and original
driver. Finite coupled uniqueness proves every restriction; no global
equation, prescribed presence history or native event is a new premise. -/
theorem physical_global_scalar (R : PhysicalGlobalData N n V Λ) (i : Fin N) (H : ℝ≥0) :
    ScalarDynamics H.coe_nonneg
      (restrictScalar H (fun t ↦ mindActivity (R.state t) i)
        (physicalGlobalActivity_continuous R i))
      (restrictScalar H (fun t ↦ R.driver t (.inr (.inl i)))
        ((continuous_apply _).comp R.driver.continuous))
      (fun t ↦ R.data.activity.ν *
        (physicalGlobalTarget R i t.toNNReal - mindActivity (R.state t.toNNReal) i)) := by
  let D := R.toFinite H
  have hx := physical_scalar_dynamics D D.coupledHistory i
  have hxp : pathCoordinate (D.response D.coupledHistory) (.inr (.inl i)) =
      restrictScalar H (fun t ↦ mindActivity (R.state t) i)
        (physicalGlobalActivity_continuous R i) := by
    ext t
    change mindActivity (D.response D.coupledHistory t) i =
      mindActivity (R.state t.val.toNNReal) i
    rw [Real.coe_toNNReal _ t.property.1]
    have he := (physicalGlobal_state_eq R H t t.property).trans
      (Set.IccExtend_val H.coe_nonneg _ t)
    exact (congrArg (fun z ↦ mindActivity z i) he).symm
  have hwp : pathCoordinate D.driver (.inr (.inl i)) =
      restrictScalar H (fun t ↦ R.driver t (.inr (.inl i)))
        ((continuous_apply _).comp R.driver.continuous) := by
    ext t
    change R.driver ⟨t, t.property.1⟩ (.inr (.inl i)) =
      R.driver t.val.toNNReal (.inr (.inl i))
    have ht : (⟨t, t.property.1⟩ : ℝ≥0) = t.val.toNNReal :=
      Subtype.ext (Real.coe_toNNReal _ t.property.1).symm
    exact congrArg (fun s ↦ R.driver s (.inr (.inl i))) ht
  have hforce := hx.congr_forcing (g := fun t ↦ R.data.activity.ν *
    (physicalGlobalTarget R i t.toNNReal - mindActivity (R.state t.toNNReal) i)) (by
      intro t ht
      have hmem : t ∈ Icc (0 : ℝ) (H : ℝ) := ⟨ht.1.le, ht.2.le⟩
      dsimp only
      unfold PhysicalCouplingData.scalarTarget physicalGlobalTarget
      rw [Real.coe_toNNReal _ ht.1.le]
      have hpulse : R.pulse t = historyPulse (D.pause true) (D.coupledHistory true).val t :=
        funext (physicalGlobal_pulse_eq R H t hmem)
      rw [physicalGlobal_input_eq R H t hmem, hpulse,
        physicalGlobal_state_eq R H t hmem]
      rfl)
  rwa [hxp, hwp] at hforce

end
end MindFormal.A699Shared
