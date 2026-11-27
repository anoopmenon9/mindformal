import MindFormal.Tools.ReceiptTiming.FundamentalMeasurability

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceiptTiming
noncomputable section
open Set MeasureTheory
open scoped Topology

variable {I : Type*} [Fintype I]

def FundamentalPair.restrict {H T : ℝ} {L : ℝ → I → I → ℝ}
    (F : FundamentalPair H L) (hT : 0 ≤ T) (hTH : T ≤ H)
    (A : ℝ → I → I → ℝ) (heq : ∀ t ∈ Icc 0 T,A t=L t) :
    FundamentalPair T A where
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
    intro t ht i j
    rw [heq t ⟨ht.1.le,ht.2.le⟩]
    exact F.ode_U t ⟨ht.1,ht.2.trans_le hTH⟩ i j
  ode_V := by
    intro t ht i j
    rw [heq t ⟨ht.1.le,ht.2.le⟩]
    exact F.ode_V t ⟨ht.1,ht.2.trans_le hTH⟩ i j
  inverse_VU := fun t ht ↦ F.inverse_VU t ⟨ht.1,ht.2.trans hTH⟩
  inverse_UV := fun t ht ↦ F.inverse_UV t ⟨ht.1,ht.2.trans hTH⟩

variable {Ω : Type*}

/-- A continuous adapted coefficient matrix produces adapted fundamental
and inverse matrices. Measurability is derived on each retained prefix, with
no future coefficient, terminal factor or measurable-choice premise. -/
theorem fundamental_adapted {H : ℝ} (_hH : 0 ≤ H)
    (ℱ : ℝ → MeasurableSpace Ω) (hℱ : Monotone ℱ)
    (L : Ω → ℝ → I → I → ℝ) (hLc : ∀ ω,Continuous (L ω))
    (hLa : ∀ t : ℝ,0 ≤ t →
      @Measurable Ω (I → I → ℝ) (ℱ t) inferInstance (fun ω ↦ L ω t))
    (F : ∀ ω,FundamentalPair H (L ω)) :
    ∀ t ∈ Icc 0 H,
      @Measurable Ω (I → I → ℝ) (ℱ t) inferInstance (fun ω ↦ (F ω).U t) ∧
      @Measurable Ω (I → I → ℝ) (ℱ t) inferInstance (fun ω ↦ (F ω).V t) := by
  intro T hT
  let : MeasurableSpace Ω := ℱ T
  let A := fun ω ↦
    (⟨fun t ↦ L ω t,(hLc ω).comp continuous_subtype_val⟩ :
      C(HorizonTime T,I → I → ℝ))
  have hAm : Measurable A := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    exact (hLa t t.property.1).mono (hℱ t.property.2) le_rfl
  let Ap := fun ω t ↦ (A ω).IccExtend hT.1 t
  have hAp : Measurable (fun p : Ω × ℝ ↦ Ap p.1 p.2) := by
    have he : Continuous (fun p : C(HorizonTime T,I → I → ℝ) × ℝ ↦
        p.1.IccExtend hT.1 p.2) := by
      change Continuous (fun p : C(HorizonTime T,I → I → ℝ) × ℝ ↦
        p.1 (Set.projIcc 0 T hT.1 p.2))
      fun_prop
    exact he.measurable.comp ((hAm.comp measurable_fst).prodMk measurable_snd)
  have hAeq (ω : Ω) (s : ℝ) (hs : s ∈ Icc 0 T) : Ap ω s=L ω s := by
    dsimp only [Ap]
    simp only [ContinuousMap.IccExtend,ContinuousMap.coe_mk]
    exact Set.IccExtend_val hT.1 (A ω) ⟨s,hs⟩
  let Fp := fun ω ↦ (F ω).restrict hT.1 hT.2 (Ap ω) (hAeq ω)
  have hh := fundamental_measurable hT.1 Ap hAp
    (fun ω ↦ (A ω).IccExtend hT.1 |>.continuous) Fp
  exact ⟨hh.1 T ⟨hT.1,le_rfl⟩,hh.2 T ⟨hT.1,le_rfl⟩⟩

theorem FundamentalPair.finiteVariation {H : ℝ} {L : ℝ → I → I → ℝ}
    (F : FundamentalPair H L) :
    (∀ i j,BoundedVariationOn (fun t ↦ F.U t i j) (uIcc 0 H)) ∧
    (∀ i j,BoundedVariationOn (fun t ↦ F.V t i j) (uIcc 0 H)) :=
  ⟨fun i j ↦ (F.ac_U i j).boundedVariationOn,
    fun i j ↦ (F.ac_V i j).boundedVariationOn⟩

end
end MindFormal.ReceiptTiming
