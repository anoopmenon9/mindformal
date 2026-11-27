import MindFormal.Example.A617Market.Acquired.ComparisonValues
import MindFormal.Example.ReceiptTiming.MainReference
import MindFormal.Example.ReceiptTiming.ReferenceStates
import MindFormal.Tools.ReceiptTiming.ReferenceReflection

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A617Market.Acquired
noncomputable section
open Set MeasureTheory MindFormal.ReceiptTiming
attribute [local instance] Classical.decEq Classical.propDecidable

def comparisonDelivery (K : ℝ) (_t : ℝ) : Fin 2 → ℝ :=
  fun d ↦ if d=0 then K else 1/100

def comparisonVelocity (K : ℝ) (v : ℝ → Fin 2 → ℝ) (t : ℝ) :
    MindState Content 2 Unit Unit :=
  Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 0)
    (Sum.elim (fun idt ↦ if idt.1=a then
      -mainRate idt.2.1*v t idt.2.1+comparisonSource K idt.2.1 else 0) (fun _ ↦ 0)))

theorem comparisonVelocity_drift (K : ℝ) (v : ℝ → Fin 2 → ℝ) (t : ℝ) :
    factoredDrift (0,comparisonDelivery K t,singleCue a,0,heldState v t)=
      comparisonVelocity K v t := by
  ext c
  rcases c with ⟨i,j⟩ | (i | (⟨i,d,s⟩ | ⟨i,l⟩))
  · rw [heldState,reference_drift_relation]; rfl
  · rw [heldState,reference_drift_activity _ _ _ _ a i (by decide)]
    simp [comparisonVelocity]
  · cases s
    rw [heldState,reference_drift_value]
    fin_cases i <;> fin_cases d <;>
      norm_num [comparisonVelocity,comparisonDelivery,mainRate,comparisonSource,a,b,
        Fin.sum_univ_succ] <;> ring
  · cases l
    rw [heldState,reference_drift_trace]
    simp [comparisonVelocity]

theorem comparisonVelocity_integrable (K : ℝ) (v : ℝ → Fin 2 → ℝ) (hv : Continuous v) :
    IntervalIntegrable (comparisonVelocity K v) volume 0 10 := by
  apply intervalIntegrable_coordinates
  intro c
  rcases c with ij | (i | (⟨i,d,s⟩ | il))
  · exact intervalIntegrable_const
  · exact intervalIntegrable_const
  · by_cases hi : i=a
    · simpa only [comparisonVelocity,Sum.elim_inr,Sum.elim_inl,hi,ite_true,Function.comp_def] using
        (((((continuous_apply d).comp hv).const_mul (-mainRate d)).intervalIntegrable 0 10).add
          (comparison_source_integrable K d))
    · simpa only [comparisonVelocity,Sum.elim_inr,Sum.elim_inl,hi,ite_false] using
        (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ (0:ℝ)) volume 0 10)
  · exact intervalIntegrable_const

theorem comparisonState_equation (K : ℝ) (v : ℝ → Fin 2 → ℝ) (hv : Continuous v)
    (he : ∀ t ∈ Icc 0 (10:ℝ),∀ d,v t d-v 0 d=
      ∫ s in (0:ℝ)..t,-mainRate d*v s d+comparisonSource K d) :
    ∀ t ∈ Icc 0 (10:ℝ),heldState v t=heldState v 0+
      ∫ s in (0:ℝ)..t,comparisonVelocity K v s := by
  intro t ht
  have hf := (comparisonVelocity_integrable K v hv).mono_set (by
    rw [uIcc_of_le ht.1,uIcc_of_le (by norm_num : (0:ℝ) ≤ 10)]
    exact Icc_subset_Icc le_rfl ht.2)
  ext c
  have hp := (ContinuousLinearMap.proj c :
    MindState Content 2 Unit Unit →L[ℝ] ℝ).intervalIntegral_comp_comm hf
  change (∫ s in (0:ℝ)..t,comparisonVelocity K v s c)=
    (∫ s in (0:ℝ)..t,comparisonVelocity K v s) c at hp
  rw [Pi.add_apply,← hp]
  rcases c with ij | (i | (⟨i,d,s⟩ | il))
  · simp [heldState,referenceState,comparisonVelocity]
  · simp [heldState,referenceState,comparisonVelocity]
  · by_cases hi : i=a
    · simpa only [heldState,referenceState,comparisonVelocity,Sum.elim_inr,Sum.elim_inl,
        hi,ite_true,add_comm] using (sub_eq_iff_eq_add.mp (he t ht d))
    · simp [heldState,referenceState,comparisonVelocity,hi]
  · simp [heldState,referenceState,comparisonVelocity]

/-- The held main reference is a constructed full reflected solution and
has the exact two-rate endpoint receipt. -/
theorem comparison_reference_exists (J K : ℝ) (hK0 : 0 ≤ K) (hK1 : K ≤ 1) :
    ∃ (v : ℝ → Fin 2 → ℝ) (hv : Continuous v),v 0=comparisonStart J ∧
      let y : C(HorizonTime (10:ℝ),MindState Content 2 Unit Unit) :=
        ⟨fun t ↦ heldState v t,(heldState_continuous v hv).comp continuous_subtype_val⟩
      reflectedForcing (by norm_num) mindFloor (comparisonVelocity K v)
        (comparisonVelocity_integrable K v hv) (heldState v 0) 0=y ∧
      v 10 0-v 10 1-1=
        (5/2:ℝ)*K-1+(J-(5/2:ℝ)*K)*Real.exp (-(8/5:ℝ))-
          (1/40:ℝ)*(1-Real.exp (-(16/5:ℝ))) := by
  obtain ⟨v,hv,hv0,he,hend⟩ := comparison_values_exists J K hK0 hK1
  refine ⟨v,hv,hv0,?_,hend⟩
  apply integral_reference_reflected
  · intro t
    exact comparisonState_equation K v hv (by simpa only [hv0] using he) t t.property
  · intro t c hc
    rcases c with ij | (i | (idt | il)) <;> simp only [mindFloor,Sum.elim_inl,Sum.elim_inr] at hc
    · cases hc
    · change 0 ≤ if i=a then (2/5:ℝ) else 0
      split_ifs <;> norm_num
    · cases hc
    · cases hc

end
end MindFormal.A617Market.Acquired
