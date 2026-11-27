import MindFormal.Tools.ReceiptTiming.MatrixTransport
import MindFormal.Tools.MeasurableReflectedODE
import MindFormal.Tools.SolverMeasurability

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceiptTiming
noncomputable section
open Set MeasureTheory
open scoped Topology NNReal BigOperators
attribute [local instance] Classical.decEq

variable {I : Type*} [Fintype I]

theorem matrixApply_bound (A : I → I → ℝ) (v : I → ℝ) :
    ‖matrixApply A v‖≤(Fintype.card I:ℝ)*‖A‖*‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  calc
    ‖matrixApply A v i‖≤∑ j : I,‖A i j*v j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : I,‖A‖*‖v‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul]
      exact mul_le_mul ((norm_le_pi_norm (A i) j).trans (norm_le_pi_norm A i))
        (norm_le_pi_norm v j) (norm_nonneg _) (norm_nonneg _)
    _ = (Fintype.card I:ℝ)*‖A‖*‖v‖ := by simp; ring

theorem matrixApply_sub (A : I → I → ℝ) (v w : I → ℝ) :
    matrixApply A (v-w)=matrixApply A v-matrixApply A w := by
  ext i
  simp [matrixApply,mul_sub,Finset.sum_sub_distrib]

theorem matrixApply_lipschitz (A : I → I → ℝ) :
    LipschitzWith ((Fintype.card I:ℝ≥0)*‖A‖₊) (matrixApply A) := by
  apply LipschitzWith.of_dist_le_mul
  intro v w
  simpa only [dist_eq_norm,← matrixApply_sub,NNReal.coe_mul,NNReal.coe_natCast,
    coe_nnnorm,mul_assoc] using matrixApply_bound A (v-w)

/-- A complete finite linear system on a fixed horizon. Measurable time
coefficients suffice; a bound at zero and a state Lipschitz constant are
derived from the matrix and forcing bounds, and no successful path is input. -/
theorem linear_system_exists {H B M : ℝ} (hH : 0≤H)
    (A : ℝ → I → I → ℝ) (f : ℝ → I → ℝ)
    (hA : Measurable A) (hf : Measurable f)
    (hB : 0≤B) (_hM : 0≤M)
    (hAb : ∀ t ∈ Icc 0 H,‖A t‖≤B)
    (hfb : ∀ t ∈ Icc 0 H,‖f t‖≤M) (start : I → ℝ) :
    ∃ x : C(HorizonTime H,I → ℝ),
      ∀ t, x t=start+∫ s in (0:ℝ)..t,matrixApply (A s) (x.IccExtend hH s)+f s := by
  let b := fun t v ↦ matrixApply (A t) v+f t
  have hm : Measurable (Function.uncurry b) := by
    unfold b Function.uncurry matrixApply
    fun_prop
  let L : ℝ≥0 := (Fintype.card I:ℝ≥0)*⟨B,hB⟩
  have hL : ∀ t ∈ Icc 0 H,LipschitzWith L (b t) := by
    intro t ht
    apply LipschitzWith.of_dist_le_mul
    intro v w
    simp only [b,dist_eq_norm,add_sub_add_right_eq_sub,← matrixApply_sub]
    apply (matrixApply_bound (A t) (v-w)).trans
    change (Fintype.card I:ℝ)*‖A t‖*‖v-w‖≤(Fintype.card I:ℝ)*B*‖v-w‖
    gcongr
    exact hAb t ht
  have hzero : ∀ t ∈ Icc 0 H,‖b t 0‖≤M := by
    intro t ht
    have hz : matrixApply (A t) 0=0 := by ext i; simp [matrixApply]
    simpa only [b,hz,zero_add] using hfb t ht
  let hi := timeDrift_intervalIntegrable hH b hm hL M hzero
  obtain ⟨x,hx,_⟩ := timeReflectedODE_global_lipschitz hH (fun _ : I ↦ false)
    b hm hL M hzero start (0 : C(HorizonTime H,I → ℝ))
  refine ⟨x,fun t ↦ ?_⟩
  ext i
  have he := (productReflection_coordinates (fun _ : I ↦ false)
    (timeReflectedInput hH b hi start 0 x) t i).2 rfl
  change timeReflectedPicard hH (fun _ : I ↦ false) b hi start 0 x t i=_ at he
  rw [hx] at he
  change x t i=(start+(∫ s in (0:ℝ)..t,b s (x.IccExtend hH s))+0) i at he
  simpa only [b,add_zero] using he

theorem continuous_linear_system_exists {H : ℝ} (hH : 0≤H)
    (A : ℝ → I → I → ℝ) (f : ℝ → I → ℝ)
    (hA : Continuous A) (hf : Continuous f) (start : I → ℝ) :
    ∃ x : C(HorizonTime H,I → ℝ),
      ∀ t, x t=start+∫ s in (0:ℝ)..t,matrixApply (A s) (x.IccExtend hH s)+f s := by
  let Ac : C(HorizonTime H,I → I → ℝ) :=
    ⟨fun t ↦ A t,hA.comp continuous_subtype_val⟩
  let fc : C(HorizonTime H,I → ℝ) :=
    ⟨fun t ↦ f t,hf.comp continuous_subtype_val⟩
  apply linear_system_exists hH A f hA.measurable hf.measurable
    (norm_nonneg Ac) (norm_nonneg fc) _ _ start
  · intro t ht
    exact Ac.norm_coe_le_norm ⟨t,ht⟩
  · intro t ht
    exact fc.norm_coe_le_norm ⟨t,ht⟩

/-- The derivative and finite-variation properties come from the constructed
integral equation. No differentiability of an innovation is used. -/
theorem continuous_linear_system_derivative {H : ℝ} (hH : 0≤H)
    (A : ℝ → I → I → ℝ) (f : ℝ → I → ℝ)
    (hA : Continuous A) (hf : Continuous f) (start : I → ℝ)
    (x : C(HorizonTime H,I → ℝ))
    (hx : ∀ t, x t=start+∫ s in (0:ℝ)..t,matrixApply (A s) (x.IccExtend hH s)+f s) :
    ∀ t ∈ Icc 0 H, HasDerivWithinAt (x.IccExtend hH)
      (matrixApply (A t) (x.IccExtend hH t)+f t) (Icc 0 H) t := by
  let g := fun s ↦ matrixApply (A s) (x.IccExtend hH s)+f s
  have hg : Continuous g := by
    unfold g matrixApply
    fun_prop
  intro t ht
  have hd := (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
    hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt).const_add start
  apply hd.hasDerivWithinAt.congr_of_mem _ ht
  intro s hs
  exact (Set.IccExtend_val hH x ⟨s,hs⟩).trans (hx ⟨s,hs⟩)

theorem continuous_linear_system_ac {H : ℝ} (hH : 0≤H)
    (A : ℝ → I → I → ℝ) (f : ℝ → I → ℝ)
    (hA : Continuous A) (hf : Continuous f) (start : I → ℝ)
    (x : C(HorizonTime H,I → ℝ))
    (hx : ∀ t, x t=start+∫ s in (0:ℝ)..t,matrixApply (A s) (x.IccExtend hH s)+f s)
    (i : I) : AbsolutelyContinuousOnInterval (fun t ↦ x.IccExtend hH t i) 0 H := by
  let g := fun s ↦ matrixApply (A s) (x.IccExtend hH s)+f s
  have hg : Continuous g := by unfold g matrixApply; fun_prop
  have hgi : IntervalIntegrable (fun s ↦ g s i) volume 0 H :=
    (continuous_apply i |>.comp hg).intervalIntegrable _ _
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ start i) 0 H :=
    (LipschitzWith.const (start i)).lipschitzOnWith.absolutelyContinuousOnInterval
  apply (hc.add (hgi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)).congr
  intro t ht
  have ht' : t ∈ Icc 0 H := by simpa only [uIcc_of_le hH] using ht
  have he := congrFun ((Set.IccExtend_val hH x ⟨t,ht'⟩).trans (hx ⟨t,ht'⟩)) i
  dsimp only [Pi.add_apply]
  calc
    start i+(∫ s in (0:ℝ)..t,g s i)=(start+∫ s in (0:ℝ)..t,g s) i := by
      rw [Pi.add_apply]
      congr 1
      exact (ContinuousLinearMap.proj i : (I → ℝ) →L[ℝ] ℝ).intervalIntegral_comp_comm
        (hg.intervalIntegrable 0 t)
    _ = x.IccExtend hH t i := he.symm

end
end MindFormal.ReceiptTiming
