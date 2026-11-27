import MindFormal.Tools.A641Awareness.MeasurableFundamental
import MindFormal.Tools.ReceiptTiming.LinearMeasurability

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Awareness
noncomputable section
open Set MeasureTheory ReceiptTiming
open scoped NNReal Topology BigOperators
attribute [local instance] Classical.decEq
attribute [local fun_prop] MeasurableFundamental.continuous_U MeasurableFundamental.continuous_V

variable {I : Type*} [Fintype I]

theorem bounded_matrix_entry_integrable {H B : ℝ} (hH : 0 ≤ H)
    (L : ℝ → I → I → ℝ) (hm : Measurable L)
    (hb : ∀ t ∈ Icc 0 H,‖L t‖ ≤ B) (i j : I) :
    IntervalIntegrable (fun t ↦ L t i j) volume 0 H := by
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hH).mpr
  apply Integrable.of_bound (by fun_prop) B
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact ((norm_le_pi_norm (L t i) j).trans (norm_le_pi_norm (L t) i)).trans (hb t ht)

/-- Measurable Picard dependence needs a finite pathwise matrix bound,
not time continuity or a measurable bound uniform across samples. -/
theorem measurable_linear_solution {Ω : Type*} [MeasurableSpace Ω]
    {H : ℝ} (hH : 0 ≤ H) (A : Ω → ℝ → I → I → ℝ)
    (hA : Measurable (fun p : Ω × ℝ ↦ A p.1 p.2))
    (hAb : ∀ ω,∃ B : ℝ,0 ≤ B ∧ ∀ t ∈ Icc 0 H,‖A ω t‖ ≤ B)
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
    obtain ⟨B,_,hb⟩ := hAb ω
    have hmA : Measurable (A ω) := hA.comp (measurable_const.prodMk measurable_id)
    have hentry (i : I) : IntervalIntegrable (fun t ↦ b ω t (y.IccExtend hH t) i) volume 0 H := by
      apply (IntervalIntegrable.sum Finset.univ (fun j _ ↦
        (bounded_matrix_entry_integrable hH (A ω) hmA hb i j).mul_continuousOn
          (g:=fun t ↦ y.IccExtend hH t j) (by fun_prop))).congr
      intro t _
      simp only [Finset.sum_apply,b,matrixApply]
    exact ⟨integrable_pi_iff.mpr (fun i ↦ (hentry i).1),
      integrable_pi_iff.mpr (fun i ↦ (hentry i).2)⟩
  have hL (ω : Ω) : ∃ L : ℝ≥0,∀ t ∈ Icc 0 H,LipschitzWith L (b ω t) := by
    obtain ⟨B,hB,hb⟩ := hAb ω
    refine ⟨(Fintype.card I:ℝ≥0)*⟨B,hB⟩,fun t ht ↦ ?_⟩
    apply LipschitzWith.of_dist_le_mul
    intro v w
    simp only [b,dist_eq_norm,← matrixApply_sub]
    apply (matrixApply_bound (A ω t) (v-w)).trans
    change (Fintype.card I:ℝ)*‖A ω t‖*‖v-w‖ ≤ (Fintype.card I:ℝ)*B*‖v-w‖
    gcongr
    exact hb t ht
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

theorem MeasurableFundamental.column_integral {H B : ℝ} (hH : 0 ≤ H)
    {L : ℝ → I → I → ℝ} (F : MeasurableFundamental H L)
    (hL : Measurable L) (hb : ∀ t ∈ Icc 0 H,‖L t‖ ≤ B)
    (t : ℝ) (ht : t ∈ Icc 0 H) (j : I) :
    (fun i ↦ F.U t i j)=(fun i ↦ matrixIdentity i j)+
      ∫ s in (0:ℝ)..t,matrixApply (L s) (fun i ↦ F.U s i j) := by
  have hi : IntervalIntegrable (fun s ↦ matrixApply (L s) (fun i ↦ F.U s i j)) volume 0 t := by
    have hentry (i : I) : IntervalIntegrable
        (fun s ↦ matrixApply (L s) (fun i ↦ F.U s i j) i) volume 0 t := by
      apply (IntervalIntegrable.sum Finset.univ (fun k _ ↦
        ((bounded_matrix_entry_integrable hH L hL hb i k).mono_set (by
          rw [uIcc_of_le ht.1,uIcc_of_le hH]
          exact Icc_subset_Icc le_rfl ht.2)).mul_continuousOn
            (g:=fun s ↦ F.U s k j) (by fun_prop))).congr
      intro s _
      simp only [matrixApply,Finset.sum_apply]
    exact ⟨integrable_pi_iff.mpr (fun i ↦ (hentry i).1),
      integrable_pi_iff.mpr (fun i ↦ (hentry i).2)⟩
  ext i
  have hac := (F.ac_U i j).mono (by
    rw [uIcc_of_le ht.1,uIcc_of_le hH]
    exact Icc_subset_Icc le_rfl ht.2)
  have he : (∫ s in (0:ℝ)..t,matrixApply (L s) (fun i ↦ F.U s i j) i)=
      F.U t i j-F.U 0 i j := by
    rw [← hac.integral_deriv_eq_sub]
    apply intervalIntegral.integral_congr_ae
    have hn : ∀ᵐ s ∂volume,s ≠ H := ae_iff.mpr (by simp)
    filter_upwards [F.ode_U,hn] with s hs hsH hsI
    rw [uIoc_of_le ht.1] at hsI
    exact ((hs ⟨hsI.1,lt_of_le_of_ne (hsI.2.trans ht.2) hsH⟩ i j).deriv).symm
  have hc := (ContinuousLinearMap.proj i : (I → ℝ) →L[ℝ] ℝ).intervalIntegral_comp_comm hi
  change (∫ s in (0:ℝ)..t,matrixApply (L s) (fun i ↦ F.U s i j) i)=
    (∫ s in (0:ℝ)..t,matrixApply (L s) (fun i ↦ F.U s i j)) i at hc
  change _=(matrixIdentity i j)+(∫ s in (0:ℝ)..t,matrixApply (L s) (fun i ↦ F.U s i j)) i
  rw [← hc]
  rw [he,F.initial_U]
  ring

theorem MeasurableFundamental.row_integral {H B : ℝ} (hH : 0 ≤ H)
    {L : ℝ → I → I → ℝ} (F : MeasurableFundamental H L)
    (hL : Measurable L) (hb : ∀ t ∈ Icc 0 H,‖L t‖ ≤ B)
    (t : ℝ) (ht : t ∈ Icc 0 H) (i : I) :
    F.V t i=matrixIdentity i+
      ∫ s in (0:ℝ)..t,matrixApply (fun j k ↦ -L s k j) (F.V s i) := by
  let g := fun s ↦ matrixApply (fun j k ↦ -L s k j) (F.V s i)
  have hi : IntervalIntegrable g volume 0 t := by
    have hentry (j : I) : IntervalIntegrable (fun s ↦ g s j) volume 0 t := by
      apply (IntervalIntegrable.sum Finset.univ (fun k _ ↦
        (((bounded_matrix_entry_integrable hH L hL hb k j).neg).mono_set (by
          rw [uIcc_of_le ht.1,uIcc_of_le hH]
          exact Icc_subset_Icc le_rfl ht.2)).mul_continuousOn
            (g:=fun s ↦ F.V s i k) (by fun_prop))).congr
      intro s _
      simp only [g,matrixApply,Finset.sum_apply,Pi.neg_apply]
    exact ⟨integrable_pi_iff.mpr (fun j ↦ (hentry j).1),
      integrable_pi_iff.mpr (fun j ↦ (hentry j).2)⟩
  ext j
  have hac := (F.ac_V i j).mono (by
    rw [uIcc_of_le ht.1,uIcc_of_le hH]
    exact Icc_subset_Icc le_rfl ht.2)
  have he : (∫ s in (0:ℝ)..t,g s j)=F.V t i j-F.V 0 i j := by
    rw [← hac.integral_deriv_eq_sub]
    apply intervalIntegral.integral_congr_ae
    have hn : ∀ᵐ s ∂volume,s ≠ H := ae_iff.mpr (by simp)
    filter_upwards [F.ode_V,hn] with s hs hsH hsI
    rw [uIoc_of_le ht.1] at hsI
    have hd := (hs ⟨hsI.1,lt_of_le_of_ne (hsI.2.trans ht.2) hsH⟩ i j).deriv
    rw [hd]
    unfold g matrixApply matrixCompose
    simp only [neg_mul,Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hc := (ContinuousLinearMap.proj j : (I → ℝ) →L[ℝ] ℝ).intervalIntegral_comp_comm hi
  change (∫ s in (0:ℝ)..t,g s j)=(∫ s in (0:ℝ)..t,g s) j at hc
  change _=(matrixIdentity i j)+(∫ s in (0:ℝ)..t,g s) j
  rw [← hc,he,F.initial_V]
  ring

variable {Ω : Type*} [MeasurableSpace Ω]

theorem measurable_fundamental_family {H : ℝ} (hH : 0 ≤ H)
    (L : Ω → ℝ → I → I → ℝ)
    (hL : Measurable (fun p : Ω × ℝ ↦ L p.1 p.2))
    (hLb : ∀ ω,∃ B : ℝ,0 ≤ B ∧ ∀ t ∈ Icc 0 H,‖L ω t‖ ≤ B)
    (F : ∀ ω,MeasurableFundamental H (L ω)) :
    (∀ t ∈ Icc 0 H,Measurable (fun ω ↦ (F ω).U t)) ∧
    (∀ t ∈ Icc 0 H,Measurable (fun ω ↦ (F ω).V t)) := by
  have hcol (j : I) : Measurable (fun ω ↦
      (⟨fun t i ↦ (F ω).U t i j,by fun_prop⟩ : C(HorizonTime H,I → ℝ))) := by
    let x := fun ω ↦
      (⟨fun t i ↦ (F ω).U t i j,by fun_prop⟩ : C(HorizonTime H,I → ℝ))
    apply measurable_linear_solution hH L hL hLb
      (fun _ i ↦ matrixIdentity i j) measurable_const x
    intro ω t
    obtain ⟨B,_,hb⟩ := hLb ω
    change (fun i ↦ (F ω).U t i j)=(fun i ↦ matrixIdentity i j)+_
    rw [(F ω).column_integral hH
      (hL.comp (measurable_const.prodMk measurable_id)) hb t t.property j]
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
    have hAb : ∀ ω,∃ B : ℝ,0 ≤ B ∧
        ∀ t ∈ Icc 0 H,‖(fun j k ↦ -L ω t k j)‖ ≤ B := by
      intro ω
      obtain ⟨B,hB,hb⟩ := hLb ω
      refine ⟨B,hB,fun t ht ↦ ?_⟩
      apply (pi_norm_le_iff_of_nonneg hB).mpr
      intro j
      apply (pi_norm_le_iff_of_nonneg hB).mpr
      intro k
      simpa only [norm_neg] using
        ((norm_le_pi_norm (L ω t k) j).trans (norm_le_pi_norm (L ω t) k)).trans (hb t ht)
    apply measurable_linear_solution hH (fun ω s j k ↦ -L ω s k j)
      (by fun_prop) hAb (fun _ ↦ matrixIdentity i) measurable_const x
    intro ω t
    obtain ⟨B,_,hb⟩ := hLb ω
    change (F ω).V t i=matrixIdentity i+_
    rw [(F ω).row_integral hH
      (hL.comp (measurable_const.prodMk measurable_id)) hb t t.property i]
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

def MeasurableFundamental.restrict {H T : ℝ} {L : ℝ → I → I → ℝ}
    (F : MeasurableFundamental H L) (hT : 0 ≤ T) (hTH : T ≤ H)
    (A : ℝ → I → I → ℝ) (heq : ∀ t ∈ Icc 0 T,A t=L t) :
    MeasurableFundamental T A where
  U := F.U
  V := F.V
  continuous_U := F.continuous_U
  continuous_V := F.continuous_V
  initial_U := F.initial_U
  initial_V := F.initial_V
  ac_U := fun i j ↦ (F.ac_U i j).mono (by
    rw [uIcc_of_le hT,uIcc_of_le (hT.trans hTH)]
    exact Icc_subset_Icc le_rfl hTH)
  ac_V := fun i j ↦ (F.ac_V i j).mono (by
    rw [uIcc_of_le hT,uIcc_of_le (hT.trans hTH)]
    exact Icc_subset_Icc le_rfl hTH)
  ode_U := by
    filter_upwards [F.ode_U] with t ht htI i j
    rw [heq t ⟨htI.1.le,htI.2.le⟩]
    exact ht ⟨htI.1,htI.2.trans_le hTH⟩ i j
  ode_V := by
    filter_upwards [F.ode_V] with t ht htI i j
    rw [heq t ⟨htI.1.le,htI.2.le⟩]
    exact ht ⟨htI.1,htI.2.trans_le hTH⟩ i j
  inverse_VU := fun t ht ↦ F.inverse_VU t ⟨ht.1,ht.2.trans hTH⟩
  inverse_UV := fun t ht ↦ F.inverse_UV t ⟨ht.1,ht.2.trans hTH⟩

omit [MeasurableSpace Ω] in
/-- Prefix measurability, rather than continuity in time, suffices for
adaptation of the inverse. The terminal U factor is applied only after
the original-noise integral has been formed with this adapted inverse. -/
theorem measurable_fundamental_adapted {H : ℝ}
    (ℱ : ℝ → MeasurableSpace Ω) (L : Ω → ℝ → I → I → ℝ)
    (hLp : ∀ T,0 ≤ T → @Measurable (Ω × HorizonTime T) (I → I → ℝ)
      ((ℱ T).prod inferInstance) inferInstance (fun p ↦ L p.1 p.2))
    (hLb : ∀ ω,∃ B : ℝ,0 ≤ B ∧ ∀ t ∈ Icc 0 H,‖L ω t‖ ≤ B)
    (F : ∀ ω,MeasurableFundamental H (L ω)) :
    ∀ t ∈ Icc 0 H,
      @Measurable Ω (I → I → ℝ) (ℱ t) inferInstance (fun ω ↦ (F ω).U t) ∧
      @Measurable Ω (I → I → ℝ) (ℱ t) inferInstance (fun ω ↦ (F ω).V t) := by
  intro T hT
  let : MeasurableSpace Ω := ℱ T
  let A := fun ω s ↦ L ω (Set.projIcc 0 T hT.1 s)
  have hproj : Measurable (Set.projIcc 0 T hT.1) := continuous_projIcc.measurable
  have hAm : Measurable (fun p : Ω × ℝ ↦ A p.1 p.2) :=
    (hLp T hT.1).comp (measurable_fst.prodMk (hproj.comp measurable_snd))
  have hAb : ∀ ω,∃ B : ℝ,0 ≤ B ∧ ∀ t ∈ Icc 0 T,‖A ω t‖ ≤ B := by
    intro ω
    obtain ⟨B,hB,hb⟩ := hLb ω
    refine ⟨B,hB,fun t _ ↦ hb _ ?_⟩
    exact ⟨(Set.projIcc 0 T hT.1 t).property.1,
      (Set.projIcc 0 T hT.1 t).property.2.trans hT.2⟩
  have hAe (ω : Ω) (s : ℝ) (hs : s ∈ Icc 0 T) : A ω s=L ω s := by
    dsimp only [A]
    rw [Set.projIcc_of_mem hT.1 hs]
  let Fp := fun ω ↦ (F ω).restrict hT.1 hT.2 (A ω) (hAe ω)
  have hh := measurable_fundamental_family hT.1 A hAm hAb Fp
  exact ⟨hh.1 T ⟨hT.1,le_rfl⟩,hh.2 T ⟨hT.1,le_rfl⟩⟩

end
end MindFormal.A641Awareness
