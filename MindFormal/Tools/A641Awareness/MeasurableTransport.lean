import MindFormal.Tools.A641Awareness.MeasurableFundamental

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.A641Awareness
noncomputable section
open Set MeasureTheory ReceiptTiming
open scoped BigOperators
attribute [local instance] Classical.decEq
variable {I : Type*} [Fintype I]

/-- Integration by parts against the original continuous innovation for
a measurable full coefficient matrix; the inverse is adapted in time. -/
theorem measurable_inverse_transport {H : ℝ} (hH : 0 ≤ H)
    (V L : ℝ → I → I → ℝ) (v f m : ℝ → I → ℝ)
    (hV : ∀ i j, AbsolutelyContinuousOnInterval (fun t ↦ V t i j) 0 H)
    (hL : ∀ i j, IntervalIntegrable (fun t ↦ L t i j) volume 0 H)
    (hv : ∀ i, ContinuousOn (fun t ↦ v t i) (uIcc 0 H))
    (hf : ∀ i, IntervalIntegrable (fun t ↦ f t i) volume 0 H)
    (hm : ∀ i, ContinuousOn (fun t ↦ m t i) (uIcc 0 H))
    (hdV : ∀ᵐ t ∂volume, t ∈ Ioo 0 H → ∀ i j,
      deriv (fun s ↦ V s i j) t = -matrixCompose (V t) (L t) i j)
    (heq : ∀ t ∈ uIcc 0 H, ∀ i,
      v t i-v 0 i =
        (∫ s in (0:ℝ)..t,matrixApply (L s) (v s) i+f s i)+(m t i-m 0 i)) (i : I) :
    matrixApply (V H) (v H) i = matrixApply (V 0) (v 0) i+
      (∫ t in (0:ℝ)..H,matrixApply (V t) (f t) i)+
      ∑ j, transportedInnovation (fun t ↦ V t i j) (fun t ↦ m t j) H := by
  have hb (j : I) : IntervalIntegrable
      (fun t ↦ matrixApply (L t) (v t) j+f t j) volume 0 H := by
    apply IntervalIntegrable.add _ (hf j)
    apply (IntervalIntegrable.sum Finset.univ
      (fun k _ ↦ (hL j k).mul_continuousOn (hv k))).congr
    intro t _
    simp only [Finset.sum_apply,matrixApply]
  have hi (j : I) := weighted_integral_equation (fun t ↦ V t i j) (fun t ↦ v t j)
    (fun t ↦ matrixApply (L t) (v t) j+f t j) (fun t ↦ m t j)
    (hV i j) (hb j) (hm j) (fun t ht ↦ heq t ht j)
  have hprod (j : I) : IntervalIntegrable
      (fun t ↦ V t i j*(matrixApply (L t) (v t) j+f t j)+
        deriv (fun s ↦ V s i j) t*v t j) volume 0 H :=
    ((hb j).continuousOn_mul (hV i j).continuousOn).add
      ((hV i j).intervalIntegrable_deriv.mul_continuousOn (hv j))
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ ↦ hi j)
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib] at hs
  rw [← intervalIntegral.integral_finsetSum (fun j _ ↦ hprod j)] at hs
  have hcancel : (∫ t in (0:ℝ)..H,∑ j,
      (V t i j*(matrixApply (L t) (v t) j+f t j)+
        deriv (fun s ↦ V s i j) t*v t j)) =
      ∫ t in (0:ℝ)..H,matrixApply (V t) (f t) i := by
    apply intervalIntegral.integral_congr_ae
    have hnH : ∀ᵐ t ∂volume, t ≠ H := ae_iff.mpr (by simp)
    filter_upwards [hdV,hnH] with t hd htH ht
    rw [uIoc_of_le hH] at ht
    have ht : t ∈ Ioo 0 H := ⟨ht.1,lt_of_le_of_ne ht.2 htH⟩
    simp_rw [hd ht,mul_add,Finset.sum_add_distrib,neg_mul,
      Finset.sum_neg_distrib]
    have hc := congrFun (matrixApply_compose (V t) (L t) (v t)) i
    change matrixApply (V t) (matrixApply (L t) (v t)) i+
      matrixApply (V t) (f t) i-matrixApply (matrixCompose (V t) (L t)) (v t) i = _
    rw [hc]
    ring
  rw [hcancel] at hs
  unfold matrixApply at hs ⊢
  linarith

/-- Variation of constants with the constructed measurable fundamental
matrices. The terminal matrix is applied after the original-innovation
integration by parts and never used as an anticipative integrand. -/
theorem MeasurableFundamental.transport {H : ℝ} (hH : 0 ≤ H)
    {L : ℝ → I → I → ℝ} (F : MeasurableFundamental H L)
    (hL : ∀ i j,IntervalIntegrable (fun t ↦ L t i j) volume 0 H)
    (v f m : ℝ → I → ℝ) (hv : Continuous v) (hm : Continuous m)
    (hf : ∀ i,IntervalIntegrable (fun t ↦ f t i) volume 0 H)
    (heq : ∀ t ∈ Icc 0 H,∀ i,
      v t i-v 0 i=(∫ s in (0:ℝ)..t,matrixApply (L s) (v s) i+f s i)+
        (m t i-m 0 i)) :
    v H=matrixApply (F.U H)
      (v 0+(fun i ↦ ∫ t in (0:ℝ)..H,matrixApply (F.V t) (f t) i)+
        (fun i ↦ ∑ j,transportedInnovation (fun t ↦ F.V t i j) (fun t ↦ m t j) H)) := by
  apply matrix_transport (F.U H) (F.V H) (v 0) (v H)
    (fun i ↦ ∫ t in (0:ℝ)..H,matrixApply (F.V t) (f t) i)
    (fun i ↦ ∑ j,transportedInnovation (fun t ↦ F.V t i j) (fun t ↦ m t j) H)
    (F.inverse_UV H ⟨hH,le_rfl⟩)
  ext i
  have hd : ∀ᵐ t ∂volume,t ∈ Ioo 0 H → ∀ i j,
      deriv (fun s ↦ F.V s i j) t = -matrixCompose (F.V t) (L t) i j := by
    filter_upwards [F.ode_V] with t ht h i j
    exact (ht h i j).deriv
  have hi := measurable_inverse_transport hH F.V L v f m F.ac_V hL
    (fun i ↦ by fun_prop) hf (fun i ↦ by fun_prop) hd
    (fun t ht i ↦ heq t (by simpa only [uIcc_of_le hH] using ht) i) i
  rw [F.initial_V,matrixApply_identity] at hi
  exact hi


end
end MindFormal.A641Awareness
