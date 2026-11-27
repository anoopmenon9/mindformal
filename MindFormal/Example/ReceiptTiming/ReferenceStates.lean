import MindFormal.Example.ReceiptTiming.AcquiredValues
import MindFormal.Example.ReceiptTiming.Factored

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceiptTiming
noncomputable section
open Set MeasureTheory
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

/-- A full reference state: the relation array is zero; activities, both
value kinds and all traces are still coordinates of the ordinary state. -/
def referenceState (x r : Content → ℝ) (v : Content → Fin 2 → ℝ) :
    MindState Content 2 Unit Unit :=
  Sum.elim (fun _ ↦ 0) (Sum.elim x
    (Sum.elim (fun idt ↦ v idt.1 idt.2.1) (fun il ↦ r il.1)))

@[simp] theorem referenceState_activity (x r : Content → ℝ)
    (v : Content → Fin 2 → ℝ) (i : Content) :
    mindActivity (referenceState x r v) i=x i := rfl
@[simp] theorem referenceState_trace (x r : Content → ℝ)
    (v : Content → Fin 2 → ℝ) (i : Content) :
    mindTrace (referenceState x r v) i ()=r i := rfl
@[simp] theorem referenceState_value (x r : Content → ℝ)
    (v : Content → Fin 2 → ℝ) (i : Content) (d : Fin 2) :
    mindValue (referenceState x r v) i d ()=v i d := rfl

theorem referenceState_continuous (x r : ℝ → Content → ℝ)
    (v : ℝ → Content → Fin 2 → ℝ) (hx : Continuous x)
    (hr : Continuous r) (hv : Continuous v) :
    Continuous (fun t ↦ referenceState (x t) (r t) (v t)) := by
  apply continuous_pi
  intro c
  rcases c with ij | (i | (idt | il))
  · exact continuous_const
  · exact (continuous_apply i).comp hx
  · exact (continuous_apply idt.2.1).comp ((continuous_apply idt.1).comp hv)
  · exact (continuous_apply il.1).comp hr

theorem reference_drift_relation (K : Fin 2 → ℝ) (u : Content → ℝ)
    (x r : Content → ℝ) (v : Content → Fin 2 → ℝ) (i j : Content) :
    factoredDrift (0,K,u,0,referenceState x r v) (.inl (i,j))=0 := by
  simp [factoredDrift,assembledDrift,factoredData,gain]

theorem reference_drift_trace (K : Fin 2 → ℝ) (u : Content → ℝ)
    (x r : Content → ℝ) (v : Content → Fin 2 → ℝ) (i : Content) :
    factoredDrift (0,K,u,0,referenceState x r v) (.inr (.inr (.inr (i,()))))=
      x i-r i := by
  simp [factoredDrift,assembledDrift,factoredData,mind,EquationInstance.drift,
    RationalMind.toInstance,data]

theorem reference_drift_value (K : Fin 2 → ℝ) (u : Content → ℝ)
    (x r : Content → ℝ) (v : Content → Fin 2 → ℝ) (i : Content) (d : Fin 2) :
    factoredDrift (0,K,u,0,referenceState x r v) (.inr (.inr (.inl (i,d,()))))=
      (if d=0 then 1 else 2)*r i*(K d+∑ j,(x j-2*r j)*v j d) := by
  simp only [factoredDrift,assembledDrift,Sum.elim_inr,Sum.elim_inl,factoredData,
    assembledResidual,assembledPresenceRate,Fintype.sum_unique,one_mul,div_one,
    referenceState_trace,referenceState_activity,referenceState_value]
  simp only [show (default:Unit)=() from rfl,referenceState_trace]
  change r i*((if d=0 then 1 else 2):ℚ)*(K d+∑ j,(x j-r j-r j)*v j d)=_
  simp_rw [show ∀ j,x j-r j-r j=x j-2*r j by intro j; ring]
  fin_cases d <;> norm_num
  all_goals ring
  all_goals simp

def singleCue (i : Content) : Content → ℝ := fun j ↦ if j=i then 1 else 0

theorem reference_drift_activity (K : Fin 2 → ℝ) (x r : Content → ℝ)
    (v : Content → Fin 2 → ℝ) (i j : Content) (hi : i<2) :
    factoredDrift (0,K,singleCue i,0,referenceState x r v) (.inr (.inl j))=
      (if j=i then 2/5 else 0)-x j := by
  have hi2 : i≠2 := by intro hh; subst i; norm_num at hi
  have hi3 : i≠3 := by intro hh; subst i; norm_num at hi
  have hu (k : Content) : factoredInput 0 K (singleCue i) k=singleCue i k := by
    unfold factoredInput singleCue
    split_ifs <;> subst_vars <;> simp_all
  have hn (k : Content) : 0 ≤ singleCue i k := by unfold singleCue; split_ifs <;> norm_num
  have hsum : ∑ k : Content,singleCue i k=1 := by simp [singleCue]
  have he : assembledInputs (factoredData 0 K) (factoredInput 0 K (singleCue i))
      0 (referenceState x r v)=singleCue i := by
    ext k
    simp [assembledInputs,factoredData,rawInput,drive,mindRelation,referenceState,
      oneContentDriftData,positivePartTransform,hu,max_eq_left (hn k),mind,
      EquationInstance.drift,RationalMind.toInstance,data]
  change (factoredData 0 K).activity.ν*(normalizedTarget
    (factoredData 0 K).activity.σ (factoredData 0 K).activity.g
    (assembledInputs _ _ _ _) j-x j)=_
  rw [he]
  have hν : (factoredData 0 K).activity.ν=1 := by
    norm_num [factoredData,mind,EquationInstance.drift,RationalMind.toInstance,data]
  have hσ : (factoredData 0 K).activity.σ=1 := by
    norm_num [factoredData,mind,EquationInstance.drift,RationalMind.toInstance,data]
  have hg : (factoredData 0 K).activity.g=1/10 := by
    norm_num [factoredData,mind,EquationInstance.drift,RationalMind.toInstance,data]
  rw [hν,hσ,hg]
  simp only [normalizedTarget,pool,hsum,one_mul]
  by_cases hj : j=i <;> simp [singleCue,hj]
  all_goals norm_num

theorem reference_drift_blank_activity (K : Fin 2 → ℝ) (x r : Content → ℝ)
    (v : Content → Fin 2 → ℝ) (j : Content) :
    factoredDrift (0,K,0,0,referenceState x r v) (.inr (.inl j))= -x j := by
  simp [factoredDrift,assembledDrift,factoredData,assembledInputs,rawInput,
    drive,referenceState,mindRelation,mindActivity,mindTrace,normalizedTarget,
    pool,positivePartTransform,factoredInput,mind,EquationInstance.drift,
    RationalMind.toInstance,data,oneContentDriftData,positivePartTransform]

def trainingState (i : Content) (K t : ℝ) : MindState Content 2 Unit Unit :=
  referenceState (fun j ↦ if j=i then trainingX t else 0)
    (fun j ↦ if j=i then trainingC t else 0)
    (fun j d ↦ if j=i ∧ d=0 then trainingValue 1 K t else 0)

theorem trainingState_zero (i : Content) (K : ℝ) : trainingState i K 0=0 := by
  ext c
  rcases c with ij | (j | (⟨j,d,t⟩ | ⟨j,l⟩)) <;>
    simp [trainingState,referenceState,training_zero.1,training_zero.2,
      trainingValue,scalarSolution]

/-- A full blank-start training block obeys the zero-coupling equation in
every coordinate; it is not just a supplied scalar value trajectory. -/
theorem trainingState_deriv (i : Content) (hi : i<2) (K t : ℝ) :
    HasDerivAt (trainingState i K)
      (factoredDrift (0,(fun d ↦ if d=0 then K else 0),singleCue i,0,
        trainingState i K t)) t := by
  apply hasDerivAt_pi.mpr
  intro c
  rcases c with ⟨j,k⟩ | (j | (⟨j,d,s⟩ | ⟨j,l⟩))
  · rw [trainingState,reference_drift_relation]
    exact hasDerivAt_const t (0:ℝ)
  · rw [trainingState,reference_drift_activity _ _ _ _ i j hi]
    by_cases hj : j=i
    · simpa [hj,trainingState,referenceState] using trainingX_deriv t
    · simpa [hj,trainingState,referenceState] using
        hasDerivAt_const t (0:ℝ)
  · cases s
    rw [trainingState,reference_drift_value]
    by_cases hj : j=i
    · subst j
      by_cases hd : d=0
      · subst d
        simpa [trainingState,referenceState,Finset.sum_ite_eq',mul_add,mul_assoc] using
          trainingValue_deriv 1 K t
      · simp only [hd,ite_false,zero_add,and_false,mul_zero]
        simpa [trainingState,referenceState,hd] using hasDerivAt_const t (0:ℝ)
    · simp only [hj,ite_false,mul_zero,zero_mul]
      simpa [trainingState,referenceState,hj] using hasDerivAt_const t (0:ℝ)
  · cases l
    rw [trainingState,reference_drift_trace]
    by_cases hj : j=i
    · simpa [hj,trainingState,referenceState] using trainingC_deriv t
    · simpa [hj,trainingState,referenceState] using
        hasDerivAt_const t (0:ℝ)

end
end MindFormal.ReceiptTiming
