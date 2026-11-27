import MindFormal.Tools.A699Shared.Chronological
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ReceiptTiming
open scoped BigOperators

variable {I : Type*} [Fintype I]

theorem matrix_forcing_integrable {H : ℝ} (A : ℝ → I → I → ℝ)
    (hA : Continuous A) (f : ℝ → I → ℝ)
    (hf : ∀ i, IntervalIntegrable (fun t ↦ f t i) volume 0 H) (i : I) :
    IntervalIntegrable (fun t ↦ matrixApply (A t) (f t) i) volume 0 H := by
  convert IntervalIntegrable.sum Finset.univ (fun j _ ↦
      (hf j).continuousOn_mul (show Continuous (fun t ↦ A t i j) by fun_prop).continuousOn)
    using 1
  ext t
  simp [matrixApply]

/-- Deterministic variation of constants with the chronological kernel.
The forcing need only be integrable. This is an ordinary integral; actual
innovation uses the adapted inverse-matrix identity separately. -/
theorem chronological_transport {H : ℝ} (hH : 0 ≤ H) {L : ℝ → I → I → ℝ}
    (F : FundamentalPair H L) (hL : Continuous L) (v f : ℝ → I → ℝ)
    (hv : Continuous v) (hf : ∀ i, IntervalIntegrable (fun t ↦ f t i) volume 0 H)
    (heq : ∀ t ∈ Icc 0 H, ∀ i,
      v t i - v 0 i = ∫ s in (0 : ℝ)..t, matrixApply (L s) (v s) i + f s i) :
    v H = chronologicalPropagator F H 0 (v 0) +
      fun i ↦ ∫ t in (0 : ℝ)..H, chronologicalPropagator F H t (f t) i := by
  have hr := F.transport hH hL v f (fun _ ↦ 0) hv continuous_const hf
    (fun t ht i ↦ by simpa only [Pi.zero_apply, sub_self, add_zero] using heq t ht i)
  have hr' : v H = matrixApply (F.U H)
      (v 0 + fun i ↦ ∫ t in (0 : ℝ)..H, matrixApply (F.V t) (f t) i) := by
    have hzero : (fun i ↦ ∑ j, transportedInnovation (fun t ↦ F.V t i j)
        (fun _ ↦ (0 : I → ℝ) j) H) = 0 := by
      ext i
      simp [transportedInnovation]
    simpa only [hzero, add_zero] using hr
  have hfi := matrix_forcing_integrable F.V F.continuous_V f hf
  rw [hr', matrixApply_add]
  simp only [chronologicalPropagator, F.initial_V, matrixOperator_identity, mul_one,
    mul_apply_eq_comp, matrixOperator_apply]
  congr 1
  ext i
  change (∑ j, F.U H i j * ∫ t in (0 : ℝ)..H, matrixApply (F.V t) (f t) j) =
    ∫ t in (0 : ℝ)..H, ∑ j, F.U H i j * matrixApply (F.V t) (f t) j
  rw [intervalIntegral.integral_finsetSum (fun j _ ↦ (hfi j).const_mul _)]
  simp only [intervalIntegral.integral_const_mul]

end
end MindFormal.A699Shared
