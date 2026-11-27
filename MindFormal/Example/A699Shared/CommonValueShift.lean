import MindFormal.Example.A699Shared.CommonValueDrift
import MindFormal.Run.A699Shared.PhysicalTranslation
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared.CommonNoise
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The strict-value run is the symmetric run plus the two original constant
value offsets. This follows from the full drift calculation and fixed-history
uniqueness, with its own native histories. Equal driver/input/pulse fields are
derived from the primitive common-noise world and the zero focus read.
Thus action-record differences are allowed and are not assumed away. -/
theorem ae_value_shift (P : Parameters) (γ : ℝ≥0) (δ : ℝ)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    ∀ᵐ ω ∂G.μ, ∀ t : ℝ, 0 ≤ t →
      (valueGlobal P γ δ G hG ω).state t =
        (global P G hG ω).state t + valueOffset δ := by
  filter_upwards [ae_fields P G hG, ae_value_fields P γ δ G hG,
    ae_content_symmetry P G hG] with ω hb hv hsym t ht
  let R := global P G hG ω
  let S := valueGlobal P γ δ G hG ω
  let H : ℝ≥0 := ⟨t, ht⟩
  let D := R.toFinite H
  let E := S.toFinite H
  have htr := physical_response_translation D E D.coupledHistory E.coupledHistory
    (valueOffset δ) (valueOffset_activity δ) (valueOffset_trace δ) (by rfl) (by
      ext s c
      change S.driver ⟨s, s.property.1⟩ c = R.driver ⟨s, s.property.1⟩ c
      rw [hv.1, hb.1]) (by
      intro s hs
      have hstate : (D.response D.coupledHistory).IccExtend D.horizon_nonneg s =
          R.state s := (physicalGlobal_state_eq R H s hs).symm
      rw [hstate]
      have huR : D.world.input (D.coupledHistory false).val s =
          fun _ ↦ P.input s := by
        rw [← physicalGlobal_input_eq R H s hs]
        unfold PhysicalGlobalData.input
        rw [hb.2, max_eq_left hs.1]
      have huS : E.world.input (E.coupledHistory false).val s =
          fun _ ↦ P.input s := by
        rw [← physicalGlobal_input_eq S H s hs]
        unfold PhysicalGlobalData.input
        rw [hv.2, max_eq_left hs.1]
      have hqR : historyPulse (D.pause true) (D.coupledHistory true).val s = 0 := by
        exact (funext (physicalGlobal_pulse_eq R H s hs)).symm.trans
          (pulse_zero P G hG ω s)
      have hqS : historyPulse (E.pause true) (E.coupledHistory true).val s = 0 := by
        exact (funext (physicalGlobal_pulse_eq S H s hs)).symm.trans
          (value_pulse_zero P γ δ G hG ω s)
      rw [huR, huS, hqR, hqS]
      exact shifted_drift P (R.state s) δ (fun _ ↦ P.input s) 0
        (hsym s hs.1).1 (hsym s hs.1).2.1)
  have he := congrArg (fun x : C(HorizonTime (H : ℝ), PhysicalState 2 1 Unit Unit) ↦
    (x ⟨t, ht, le_rfl⟩).val) htr
  have hR := (physicalGlobal_state_eq R H t ⟨ht, le_rfl⟩).trans
    (Set.IccExtend_val H.coe_nonneg _ ⟨t, ht, le_rfl⟩)
  have hS := (physicalGlobal_state_eq S H t ⟨ht, le_rfl⟩).trans
    (Set.IccExtend_val H.coe_nonneg _ ⟨t, ht, le_rfl⟩)
  change D.response D.coupledHistory ⟨t, ht, le_rfl⟩ + valueOffset δ =
    E.response E.coupledHistory ⟨t, ht, le_rfl⟩ at he
  exact hS.trans (he.symm.trans (congrArg (fun z ↦ z + valueOffset δ) hR.symm))

end
end MindFormal.A699Shared.CommonNoise
