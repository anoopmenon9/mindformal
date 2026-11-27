import MindFormal.Tools.A699Shared.Chronological
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ReceiptTiming
open scoped NNReal Nat

variable {I : Type*} [Fintype I]

theorem coefficientMass_shifted (L : ℝ → I → I → ℝ) (hL : Continuous L) (w h : ℝ) :
    coefficientMass (shiftedCoefficient L hL w) h =
      ∫ t in w..(w + h), ‖matrixOperator (L t)‖ := by
  simpa only [coefficientMass, shiftedCoefficient, ContinuousMap.coe_mk, add_zero] using
    intervalIntegral.integral_comp_add_left (a := 0) (b := h)
      (fun t ↦ ‖matrixOperator (L t)‖) w

/-- The printed H4 bound for any majorant of the actual integral norm,
on an arbitrary closed subinterval. Includes the zero-mass case. -/
theorem chronological_tail_budget {H : ℝ} {L : ℝ → I → I → ℝ}
    (F : FundamentalPair H L) (hL : Continuous L) (w : ℝ) (hw : 0 ≤ w)
    (h : ℝ≥0) (hwh : w + h ≤ H) (A : ℝ)
    (hA : (∫ t in w..(w + h), ‖matrixOperator (L t)‖) ≤ A) (j : ℕ) :
    ‖chronologicalPropagator F (w + h) w -
      ∑ k ∈ Finset.range (j + 1), orderedTerm (shiftedCoefficient L hL w) k h‖ ≤
        Real.exp A * A ^ (j + 1) / (j + 1)! := by
  have hmass := coefficientMass_nonneg (shiftedCoefficient L hL w) h.coe_nonneg
  have hbound : coefficientMass (shiftedCoefficient L hL w) h ≤ A := by
    rwa [coefficientMass_shifted]
  exact (chronological_tail F hL w hw h hwh (j + 1)).trans (by gcongr)

end
end MindFormal.A699Shared
