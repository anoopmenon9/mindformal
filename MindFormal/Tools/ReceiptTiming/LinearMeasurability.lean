import MindFormal.Tools.ReceiptTiming.LinearSystem

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceiptTiming
noncomputable section
open Set MeasureTheory
open scoped NNReal Topology

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]

/-- Measurability of any family solving the complete linear integral
equation follows from the measurable Picard iterates. The pathwise bound is
derived on the compact horizon and need not be measurable or uniform in ω. -/
theorem linear_solution_measurable {H : ℝ} (hH : 0 ≤ H)
    (A : Ω → ℝ → I → I → ℝ)
    (hA : Measurable (fun p : Ω × ℝ ↦ A p.1 p.2))
    (hAc : ∀ ω,Continuous (A ω))
    (start : Ω → I → ℝ) (hs : Measurable start)
    (x : Ω → C(HorizonTime H,I → ℝ))
    (hx : ∀ ω t,x ω t=start ω+
      ∫ s in (0:ℝ)..t,matrixApply (A ω s) ((x ω).IccExtend hH s)) :
    Measurable x := by
  let b := fun ω t v ↦ matrixApply (A ω t) v
  have hm : Measurable (fun p : (Ω × ℝ) × (I → ℝ) ↦ b p.1.1 p.1.2 p.2) := by
    unfold b matrixApply
    fun_prop
  have hi (ω : Ω) (y : C(HorizonTime H,I → ℝ)) :
      IntervalIntegrable (fun t ↦ b ω t (y.IccExtend hH t)) volume 0 H := by
    apply Continuous.intervalIntegrable
    unfold b matrixApply
    fun_prop
  have hL (ω : Ω) : ∃ L : ℝ≥0,∀ t ∈ Icc 0 H,LipschitzWith L (b ω t) := by
    let Ac : C(HorizonTime H,I → I → ℝ) :=
      ⟨fun t ↦ A ω t,(hAc ω).comp continuous_subtype_val⟩
    refine ⟨(Fintype.card I:ℝ≥0)*‖Ac‖₊,fun t ht ↦ ?_⟩
    apply LipschitzWith.of_dist_le_mul
    intro v w
    simp only [b,dist_eq_norm,← matrixApply_sub]
    apply (matrixApply_bound (A ω t) (v-w)).trans
    change (Fintype.card I:ℝ)*‖A ω t‖*‖v-w‖ ≤
      (Fintype.card I:ℝ)*‖Ac‖*‖v-w‖
    gcongr
    exact Ac.norm_coe_le_norm ⟨t,ht⟩
  apply timeReflectedSolution_measurable hH (fun _ : I ↦ false) b hm hi hL
    start (fun _ ↦ 0) x hs measurable_const
  intro ω
  ext t i
  have he := (productReflection_coordinates (fun _ : I ↦ false)
    (timeReflectedInput hH (b ω) (hi ω) (start ω) 0 (x ω)) t i).2 rfl
  change timeReflectedPicard hH (fun _ : I ↦ false) (b ω) (hi ω)
    (start ω) 0 (x ω) t i=_ at he
  rw [he]
  change (start ω+(∫ s in (0:ℝ)..t,b ω s ((x ω).IccExtend hH s))+0) i=x ω t i
  simpa only [b,add_zero] using (congrFun (hx ω t) i).symm

end
end MindFormal.ReceiptTiming
