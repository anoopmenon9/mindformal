import MindFormal.Example.A617Market.Acquired.Experiment
import MindFormal.Example.ReceiptTiming.Factored
import MindFormal.Run.PhysicalCoupledAssembly

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A617Market.Acquired
noncomputable section
open Set MeasureTheory MindFormal.ReceiptTiming
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

theorem canonical_data (ε : ℝ) : canonicalPresenceData (mind ε).drift=(mind ε).drift := rfl

/-- The finite path used in the comparison is the actual native response,
with both endogenous records and the complete physical equation. -/
def actualFinite (P : Preparation) (arm : Arm) {ε γ : ℝ}
    (hε : 0 < ε) (hγ : 0 < γ) (G : EquationGround Ω Source)
    (hG : CompletedEquationGround G) (ω : Ω) :=
  ((experiment P arm hε hγ G hG).supportHistory ω).toFinite
    ⟨P.H,P.horizon_positive.le⟩

theorem actualFinite_data (P : Preparation) (arm : Arm) {ε γ : ℝ}
    (hε : 0 < ε) (hγ : 0 < γ) (G : EquationGround Ω Source)
    (hG : CompletedEquationGround G) (ω : Ω) :
    (actualFinite P arm hε hγ G hG ω).data=(mind ε).drift := rfl

theorem actualFinite_start (P : Preparation) (arm : Arm) {ε γ : ℝ}
    (hε : 0 < ε) (hγ : 0 < γ) (G : EquationGround Ω Source)
    (hG : CompletedEquationGround G) (ω : Ω) :
    (actualFinite P arm hε hγ G hG ω).start.val=0 := rfl

theorem actualFinite_state (P : Preparation) (arm : Arm) {ε γ : ℝ}
    (hε : 0 < ε) (hγ : 0 < γ) (G : EquationGround Ω Source)
    (hG : CompletedEquationGround G) (ω : Ω) (t : HorizonTime P.H) :
    ((experiment P arm hε hγ G hG).supportHistory ω).state t=
      (actualFinite P arm hε hγ G hG ω).response
        (actualFinite P arm hε hγ G hG ω).coupledHistory t := by
  rw [physicalGlobal_state_eq _ ⟨P.H,P.horizon_positive.le⟩ t t.property]
  exact Set.IccExtend_val P.horizon_positive.le _ t

theorem actualFinite_driver_bound (P : Preparation) (arm : Arm) {ε γ b : ℝ}
    (hε : 0 < ε) (hγ : 0 < γ) (G : EquationGround Ω Source)
    (hG : CompletedEquationGround G) (ω : Ω) (hb : 0 ≤ b)
    (hw : ∀ t : ℝ≥0,t ≤ P.H → ∀ c,
      |((experiment P arm hε hγ G hG).supportHistory ω).driver t c| ≤ b) :
    ‖(actualFinite P arm hε hγ G hG ω).driver‖ ≤ b := by
  apply (ContinuousMap.norm_le _ hb).mpr
  intro t
  apply (pi_norm_le_iff_of_nonneg hb).mpr
  intro c
  exact hw ⟨t,t.property.1⟩ t.property.2 c

end
end MindFormal.A617Market.Acquired
