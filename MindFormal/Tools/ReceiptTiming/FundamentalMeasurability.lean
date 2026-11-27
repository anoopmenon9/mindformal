import MindFormal.Tools.ReceiptTiming.Fundamental
import MindFormal.Tools.ReceiptTiming.LinearMeasurability

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceiptTiming
noncomputable section
open Set MeasureTheory
open scoped Topology BigOperators
attribute [local fun_prop] FundamentalPair.continuous_U FundamentalPair.continuous_V

variable {I : Type*} [Fintype I]

theorem FundamentalPair.column_integral {H : ℝ} {L : ℝ → I → I → ℝ}
    (F : FundamentalPair H L) (hL : Continuous L) (t : ℝ) (ht : t ∈ Icc 0 H) (j : I) :
    (fun i ↦ F.U t i j)=(fun i ↦ matrixIdentity i j)+
      ∫ s in (0:ℝ)..t,matrixApply (L s) (fun i ↦ F.U s i j) := by
  have hc : Continuous (fun s i ↦ F.U s i j) := by fun_prop
  have hg : Continuous (fun s ↦ matrixApply (L s) (fun i ↦ F.U s i j)) := by
    unfold matrixApply
    fun_prop
  have hd (s : ℝ) (hs : s ∈ Ioo 0 t) :
      HasDerivAt (fun s i ↦ F.U s i j)
        (matrixApply (L s) (fun i ↦ F.U s i j)) s := by
    apply hasDerivAt_pi.mpr
    intro i
    exact F.ode_U s ⟨hs.1,hs.2.trans_le ht.2⟩ i j
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    hc.continuousOn hd (hg.intervalIntegrable 0 t)
  rw [hi]
  have h0 : (fun i ↦ F.U 0 i j)=(fun i ↦ matrixIdentity i j) := by rw [F.initial_U]
  rw [h0]
  abel

theorem FundamentalPair.row_integral {H : ℝ} {L : ℝ → I → I → ℝ}
    (F : FundamentalPair H L) (hL : Continuous L) (t : ℝ) (ht : t ∈ Icc 0 H) (i : I) :
    F.V t i=matrixIdentity i+
      ∫ s in (0:ℝ)..t,matrixApply (fun j k ↦ -L s k j) (F.V s i) := by
  have hc : Continuous (fun s ↦ F.V s i) := by fun_prop
  have hg : Continuous (fun s ↦ matrixApply (fun j k ↦ -L s k j) (F.V s i)) := by
    unfold matrixApply
    fun_prop
  have hd (s : ℝ) (hs : s ∈ Ioo 0 t) :
      HasDerivAt (fun s ↦ F.V s i)
        (matrixApply (fun j k ↦ -L s k j) (F.V s i)) s := by
    apply hasDerivAt_pi.mpr
    intro j
    convert F.ode_V s ⟨hs.1,hs.2.trans_le ht.2⟩ i j using 1
    simp only [matrixApply,matrixCompose,neg_mul,Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    hc.continuousOn hd (hg.intervalIntegrable 0 t)
  rw [hi,F.initial_V]
  abel

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Neither a measurable choice of matrix solutions nor a measurable
pathwise bound is assumed. The local equations identify each selected column
and inverse row with the measurable Picard limit. -/
theorem fundamental_measurable {H : ℝ} (hH : 0 ≤ H)
    (L : Ω → ℝ → I → I → ℝ)
    (hL : Measurable (fun p : Ω × ℝ ↦ L p.1 p.2))
    (hLc : ∀ ω,Continuous (L ω)) (F : ∀ ω,FundamentalPair H (L ω)) :
    (∀ t ∈ Icc 0 H,Measurable (fun ω ↦ (F ω).U t)) ∧
    (∀ t ∈ Icc 0 H,Measurable (fun ω ↦ (F ω).V t)) := by
  have hcol (j : I) : Measurable (fun ω ↦
      (⟨fun t i ↦ (F ω).U t i j,by fun_prop⟩ : C(HorizonTime H,I → ℝ))) := by
    let x := fun ω ↦
      (⟨fun t i ↦ (F ω).U t i j,by fun_prop⟩ : C(HorizonTime H,I → ℝ))
    apply linear_solution_measurable hH L hL hLc
      (fun _ i ↦ matrixIdentity i j) measurable_const x
    intro ω t
    change (fun i ↦ (F ω).U t i j)=(fun i ↦ matrixIdentity i j)+_
    rw [(F ω).column_integral (hLc ω) t t.property j]
    congr 1
    apply intervalIntegral.integral_congr_Ioo_of_le t.property.1
    intro s hs
    have he : ((x ω).IccExtend hH) s=(fun i ↦ (F ω).U s i j) := by
      simp only [ContinuousMap.IccExtend,ContinuousMap.coe_mk]
      exact Set.IccExtend_val hH (x ω) ⟨s,hs.1.le,hs.2.le.trans t.property.2⟩
    exact congrArg (matrixApply (L ω s)) he.symm
  have hrow (i : I) : Measurable (fun ω ↦
      (⟨fun t ↦ (F ω).V t i,by fun_prop⟩ : C(HorizonTime H,I → ℝ))) := by
    let x := fun ω ↦
      (⟨fun t ↦ (F ω).V t i,by fun_prop⟩ : C(HorizonTime H,I → ℝ))
    apply linear_solution_measurable hH (fun ω s j k ↦ -L ω s k j)
      (by fun_prop) (fun ω ↦ by fun_prop)
      (fun _ ↦ matrixIdentity i) measurable_const x
    intro ω t
    change (F ω).V t i=matrixIdentity i+_
    rw [(F ω).row_integral (hLc ω) t t.property i]
    congr 1
    apply intervalIntegral.integral_congr_Ioo_of_le t.property.1
    intro s hs
    have he : ((x ω).IccExtend hH) s=(F ω).V s i := by
      simp only [ContinuousMap.IccExtend,ContinuousMap.coe_mk]
      exact Set.IccExtend_val hH (x ω) ⟨s,hs.1.le,hs.2.le.trans t.property.2⟩
    exact congrArg (matrixApply (fun j k ↦ -L ω s k j)) he.symm
  constructor
  · intro t ht
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    exact (measurable_pi_apply i).comp
      ((ContinuousMap.measurable_eval ⟨t,ht⟩).comp (hcol j))
  · intro t ht
    apply Measurable.of_eval
    intro i
    exact (ContinuousMap.measurable_eval ⟨t,ht⟩).comp (hrow i)

end
end MindFormal.ReceiptTiming
