import MindFormal.Run.A617Settling.FreeCoordinates
import MindFormal.Run.A617Settling.EvolutionTrace
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! D4 is determined by the full free activity path after removal of the
other drifts. The retained trace is neither reset nor removed by the tilt. -/
namespace MindFormal.A617Settling.Evolution
noncomputable section
open Set MeasureTheory
open scoped NNReal

theorem trace_free_endpoint (R : Evolution 1 2 Unit Unit) (hrate : R.data.rate () = 1)
    (H : ℝ≥0) (ε : ℝ) (w : C(Icc (0 : ℝ≥0) H, ℝ))
    (hw : ∀ t : Icc (0 : ℝ≥0) H,
      (∫ s in (0 : ℝ)..(t : ℝ),
        assembledDrift R.data (R.input s) (R.pulse s) (R.state s) (.inr (.inl 0))) +
        R.driver t (.inr (.inl 0)) = ε * w t) :
    mindTrace (R.state H) 0 () = freeTraceEndpoint H
      (mindActivity R.start.val 0) (mindTrace R.start.val 0 ()) ε w := by
  have hp := R.activity_free_path H 0 ε w hw
  have hx (t : ℝ) (ht : t ∈ Icc 0 (H : ℝ)) :
      mindActivity (R.state t) 0 =
        (freeActivityPath H (mindActivity R.start.val 0) ε w).IccExtend H.coe_nonneg t := by
    change mindActivity (R.state t) 0 = Set.IccExtend H.coe_nonneg
      (freeActivityPath H (mindActivity R.start.val 0) ε w) t
    rw [Set.IccExtend_val H.coe_nonneg _ ⟨t,ht⟩]
    exact (congrArg (fun z ↦ mindActivity z 0) (R.state_at H ⟨t,ht⟩)).trans
      (congrArg (fun p : C(HorizonTime (H : ℝ), ℝ) ↦ p ⟨t,ht⟩) hp)
  have he := R.native_trace_convolution_from 0 () (a := 0) (t := H) le_rfl H.coe_nonneg
  simp only [zero_add,hrate,R.state_zero,expConv,neg_one_mul,one_mul] at he
  rw [he]
  unfold freeTraceEndpoint
  congr 2
  apply intervalIntegral.integral_congr
  intro t ht
  dsimp only
  rw [uIcc_of_le H.coe_nonneg] at ht
  rw [hx t ht]

end
end MindFormal.A617Settling.Evolution
