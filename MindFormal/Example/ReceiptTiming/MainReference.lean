import MindFormal.Example.ReceiptTiming.MainValues
import MindFormal.Example.ReceiptTiming.ReferenceStates
import MindFormal.Tools.ReceiptTiming.ReferenceReflection

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceiptTiming
noncomputable section
open Set MeasureTheory
attribute [local instance] Classical.decEq Classical.propDecidable

def mainDelivery (arm : Arm) (t : ℝ) : Fin 2 → ℝ :=
  fun d ↦ if d=0 then mainReward arm t else 1/100

def heldState (v : ℝ → Fin 2 → ℝ) (t : ℝ) : MindState Content 2 Unit Unit :=
  referenceState (fun i ↦ if i=a then 2/5 else 0)
    (fun i ↦ if i=a then 2/5 else 0)
    (fun i d ↦ if i=a then v t d else if i=b ∧ d=0 then 1 else 0)

def heldVelocity (arm : Arm) (v : ℝ → Fin 2 → ℝ) (t : ℝ) :
    MindState Content 2 Unit Unit :=
  Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 0)
    (Sum.elim (fun idt ↦ if idt.1=a then
      -mainRate idt.2.1*v t idt.2.1+mainSource arm t idt.2.1 else 0) (fun _ ↦ 0)))

theorem heldState_continuous (v : ℝ → Fin 2 → ℝ) (hv : Continuous v) :
    Continuous (heldState v) := by
  apply referenceState_continuous _ _ _ continuous_const continuous_const
  apply continuous_pi
  intro i
  apply continuous_pi
  intro d
  by_cases hi : i=a
  · simpa only [hi,ite_true,Function.comp_def] using (continuous_apply d).comp hv
  · simpa only [hi,ite_false] using (continuous_const :
      Continuous (fun _ : ℝ ↦ if i=b ∧ d=0 then (1:ℝ) else 0))

theorem heldVelocity_drift (arm : Arm) (v : ℝ → Fin 2 → ℝ) (t : ℝ) :
    factoredDrift (0,mainDelivery arm t,singleCue a,0,heldState v t)=heldVelocity arm v t := by
  ext c
  rcases c with ⟨i,j⟩ | (i | (⟨i,d,s⟩ | ⟨i,l⟩))
  · rw [heldState,reference_drift_relation]; rfl
  · rw [heldState,reference_drift_activity _ _ _ _ a i (by decide)]
    simp [heldVelocity]
  · cases s
    rw [heldState,reference_drift_value]
    fin_cases i <;> fin_cases d <;>
      norm_num [heldVelocity,mainDelivery,mainRate,mainSource,a,b,Fin.sum_univ_succ] <;> ring
  · cases l
    rw [heldState,reference_drift_trace]
    simp [heldVelocity]

theorem heldVelocity_integrable (arm : Arm) (v : ℝ → Fin 2 → ℝ) (hv : Continuous v) :
    IntervalIntegrable (heldVelocity arm v) volume 0 10 := by
  apply intervalIntegrable_coordinates
  intro c
  rcases c with ij | (i | (⟨i,d,s⟩ | il))
  · exact intervalIntegrable_const
  · exact intervalIntegrable_const
  · by_cases hi : i=a
    · simpa only [heldVelocity,Sum.elim_inr,Sum.elim_inl,hi,ite_true,Function.comp_def] using
        (((((continuous_apply d).comp hv).const_mul (-mainRate d)).intervalIntegrable 0 10).add
          (main_source_integrable arm d))
    · simpa only [heldVelocity,Sum.elim_inr,Sum.elim_inl,hi,ite_false] using
        (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ (0:ℝ)) volume 0 10)
  · exact intervalIntegrable_const

theorem heldState_equation (arm : Arm) (v : ℝ → Fin 2 → ℝ) (hv : Continuous v)
    (he : ∀ t ∈ Icc 0 (10:ℝ),∀ d,v t d-v 0 d=
      ∫ s in (0:ℝ)..t,-mainRate d*v s d+mainSource arm s d) :
    ∀ t ∈ Icc 0 (10:ℝ),heldState v t=heldState v 0+
      ∫ s in (0:ℝ)..t,heldVelocity arm v s := by
  intro t ht
  have hf := (heldVelocity_integrable arm v hv).mono_set (by
    rw [uIcc_of_le ht.1,uIcc_of_le (by norm_num : (0:ℝ) ≤ 10)]
    exact Icc_subset_Icc le_rfl ht.2)
  ext c
  have hp := (ContinuousLinearMap.proj c :
    MindState Content 2 Unit Unit →L[ℝ] ℝ).intervalIntegral_comp_comm hf
  change (∫ s in (0:ℝ)..t,heldVelocity arm v s c)=
    (∫ s in (0:ℝ)..t,heldVelocity arm v s) c at hp
  rw [Pi.add_apply,← hp]
  rcases c with ij | (i | (⟨i,d,s⟩ | il))
  · simp [heldState,referenceState,heldVelocity]
  · simp [heldState,referenceState,heldVelocity]
  · by_cases hi : i=a
    · simpa only [heldState,referenceState,heldVelocity,Sum.elim_inr,Sum.elim_inl,
        hi,ite_true,add_comm] using (sub_eq_iff_eq_add.mp (he t ht d))
    · simp [heldState,referenceState,heldVelocity,hi]
  · simp [heldState,referenceState,heldVelocity]

/-- The held main reference is a constructed full reflected solution and
has the exact two-rate endpoint receipt. -/
theorem held_reference_exists (arm : Arm) :
    ∃ (v : ℝ → Fin 2 → ℝ) (hv : Continuous v),v 0=mainStart ∧
      let y : C(HorizonTime (10:ℝ),MindState Content 2 Unit Unit) :=
        ⟨fun t ↦ heldState v t,(heldState_continuous v hv).comp continuous_subtype_val⟩
      reflectedForcing (by norm_num) mindFloor (heldVelocity arm v)
        (heldVelocity_integrable arm v hv) (heldState v 0) 0=y ∧
      v 10 0-v 10 1-1=referenceSteady+(match arm with
        | .lateGood => referenceShift | .lateBad => -referenceShift | .steady => 0) := by
  obtain ⟨v,hv,hv0,he,hend⟩ := main_values_exists arm
  refine ⟨v,hv,hv0,?_,hend⟩
  apply integral_reference_reflected
  · intro t
    exact heldState_equation arm v hv (by simpa only [hv0] using he) t t.property
  · intro t c hc
    rcases c with ij | (i | (idt | il)) <;> simp only [mindFloor,Sum.elim_inl,Sum.elim_inr] at hc
    · cases hc
    · change 0 ≤ if i=a then (2/5:ℝ) else 0
      split_ifs <;> norm_num
    · cases hc
    · cases hc

end
end MindFormal.ReceiptTiming
