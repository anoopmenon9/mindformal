import MindFormal.Tools.A699Shared.OrderedUniqueness
import MindFormal.Tools.A699Shared.MatrixOperator
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ReceiptTiming
open scoped NNReal Topology Nat

variable {I : Type*} [Fintype I]

def shiftedCoefficient (L : ℝ → I → I → ℝ) (hL : Continuous L) (w : ℝ) :
    C(ℝ, (I → ℝ) →L[ℝ] (I → ℝ)) :=
  ⟨fun t ↦ matrixOperator (L (w + t)),
    matrixOperator.continuous.comp (hL.comp (continuous_const.add continuous_id))⟩

def chronologicalPropagator {H : ℝ} {L : ℝ → I → I → ℝ}
    (F : FundamentalPair H L) (t w : ℝ) : (I → ℝ) →L[ℝ] (I → ℝ) :=
  matrixOperator (F.U t) * matrixOperator (F.V w)

/-- The chronological series on every subinterval is the full finite
content propagator. No coefficient commutation, positivity of its entries,
or held presence is required. -/
theorem chronological_segment {H : ℝ} {L : ℝ → I → I → ℝ}
    (F : FundamentalPair H L) (hL : Continuous L) (w : ℝ) (hw : 0 ≤ w)
    (h : ℝ≥0) (hwh : w + h ≤ H) (t : HorizonTime h) :
    chronologicalPropagator F (w + t) w = orderedSeries (shiftedCoefficient L hL w) h t := by
  have hU := F.continuous_U
  let P : C(HorizonTime h, (I → ℝ) →L[ℝ] (I → ℝ)) :=
    ⟨fun s ↦ chronologicalPropagator F (w + s) w, by
      unfold chronologicalPropagator
      exact (matrixOperator.continuous.comp
        (hU.comp (continuous_const.add continuous_subtype_val))).mul continuous_const⟩
  have hp : Continuous (fun s : ℝ ↦ chronologicalPropagator F (w + s) w) := by
    unfold chronologicalPropagator
    exact (matrixOperator.continuous.comp
      (hU.comp (continuous_const.add continuous_id))).mul continuous_const
  have hd (s : ℝ) (hs : s ∈ Ioo 0 (h : ℝ)) :
      HasDerivAt (fun s ↦ chronologicalPropagator F (w + s) w)
        (shiftedCoefficient L hL w s * chronologicalPropagator F (w + s) w) s := by
    have hws : w + s ∈ Ioo 0 H := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hu := hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ F.ode_U _ hws i j
    have huc : HasDerivAt (fun s ↦ F.U (w + s))
        (matrixCompose (L (w + s)) (F.U (w + s))) s := by
      simpa only [one_smul, Function.comp_def] using hu.scomp s ((hasDerivAt_id s).const_add w)
    have hc := (matrixOperator (I := I)).hasFDerivAt.comp_hasDerivAt s huc
    simpa only [Function.comp_def, matrixOperator_compose, shiftedCoefficient,
      ContinuousMap.coe_mk, chronologicalPropagator, mul_assoc] using
      hc.mul_const (matrixOperator (F.V w))
  have hp0 : chronologicalPropagator F (w + 0) w = 1 := by
    unfold chronologicalPropagator
    rw [add_zero, ← matrixOperator_compose, F.inverse_UV w ⟨hw, by linarith [h.coe_nonneg]⟩,
      matrixOperator_identity]
  have heq : P = ContinuousMap.const _ 1 + orderedVolterra (shiftedCoefficient L hL w) h P := by
    apply ContinuousMap.ext
    intro u
    have hc : Continuous (fun s : ℝ ↦
        shiftedCoefficient L hL w s * chronologicalPropagator F (w + s) w) :=
      (shiftedCoefficient L hL w).continuous.mul hp
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le u.property.1
      hp.continuousOn (fun s hs ↦ hd s ⟨hs.1, hs.2.trans_le u.property.2⟩)
      (hc.intervalIntegrable 0 u)
    rw [hp0] at hi
    change chronologicalPropagator F (w + u) w = 1 +
      ∫ s in (0 : ℝ)..(u : ℝ), shiftedCoefficient L hL w s * P.IccExtend h.coe_nonneg s
    calc
      _ = 1 + ∫ s in (0 : ℝ)..(u : ℝ),
          shiftedCoefficient L hL w s * chronologicalPropagator F (w + s) w := by rw [hi]; abel
      _ = _ := by
        congr 1
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le u.property.1] at hs
        dsimp only
        congr 1
        exact (Set.IccExtend_val h.coe_nonneg P ⟨s, hs.1, hs.2.trans u.property.2⟩).symm
  exact congrArg (fun f : C(HorizonTime h, (I → ℝ) →L[ℝ] (I → ℝ)) ↦ f t)
    (orderedSeries_unique _ h P heq)

/-- H4's error after retaining degrees below `k`; `k=j+1` is its stated
tail after degree `j`. The norm is the bank's induced operator norm. -/
theorem chronological_tail {H : ℝ} {L : ℝ → I → I → ℝ}
    (F : FundamentalPair H L) (hL : Continuous L) (w : ℝ) (hw : 0 ≤ w)
    (h : ℝ≥0) (hwh : w + h ≤ H) (k : ℕ) :
    ‖chronologicalPropagator F (w + h) w -
      ∑ j ∈ Finset.range k, orderedTerm (shiftedCoefficient L hL w) j h‖ ≤
      Real.exp (coefficientMass (shiftedCoefficient L hL w) h) *
        coefficientMass (shiftedCoefficient L hL w) h ^ k / k ! := by
  rw [chronological_segment F hL w hw h hwh ⟨h, h.coe_nonneg, le_rfl⟩]
  have hb := orderedSeries_tail (shiftedCoefficient L hL w) h k
  simpa only [ContinuousMap.sub_apply, ContinuousMap.sum_apply, orderedTermPath,
    ContinuousMap.coe_mk] using (ContinuousMap.norm_coe_le_norm
    (orderedSeries (shiftedCoefficient L hL w) h -
      ∑ j ∈ Finset.range k, orderedTermPath (shiftedCoefficient L hL w) h j)
        ⟨h, h.coe_nonneg, le_rfl⟩).trans hb

end
end MindFormal.A699Shared
