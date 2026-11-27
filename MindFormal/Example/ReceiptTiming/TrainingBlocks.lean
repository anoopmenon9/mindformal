import MindFormal.Example.ReceiptTiming.ReferenceStates
import MindFormal.Tools.ReceiptTiming.Join

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceiptTiming
noncomputable section
open Set MeasureTheory
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem residualX_deriv (x t : ℝ) :
    HasDerivAt (residualX x) (-residualX x t) t := by
  convert (((hasDerivAt_neg t).exp).const_mul x) using 1
  · rfl
  · dsimp [residualX]
    ring

@[simp] theorem finiteWashMultiplier_zero (η x r : ℝ) :
    finiteWashMultiplier η x r 0=1 := by
  unfold finiteWashMultiplier residualC residualEnergy
  norm_num
  ring
  simp

theorem finiteWashMultiplier_deriv (η x r t : ℝ) :
    HasDerivAt (finiteWashMultiplier η x r)
      (η*residualC x r t*(residualX x t-2*residualC x r t)*
        finiteWashMultiplier η x r t) t := by
  convert (((((residualC_deriv x r t).pow 2).sub_const (r^2)).const_mul (η/2)).sub
    ((residualEnergy_deriv x r t).const_mul η)).exp using 1
  · rfl
  · dsimp [finiteWashMultiplier]
    ring

def washState (i : Content) (x r v t : ℝ) : MindState Content 2 Unit Unit :=
  referenceState (fun j ↦ if j=i then residualX x t else 0)
    (fun j ↦ if j=i then residualC x r t else 0)
    (fun j d ↦ if j=i ∧ d=0 then v*finiteWashMultiplier 1 x r t else 0)

theorem training_wash_match (i : Content) (K B : ℝ) :
    trainingState i K B=washState i (trainingX B) (trainingC B)
      (trainingValue 1 K B) 0 := by
  ext c
  rcases c with ij | (j | (⟨j,d,s⟩ | ⟨j,l⟩)) <;>
    simp [trainingState,washState,referenceState,residualX,residualC]

theorem washState_deriv (i : Content) (x r v t : ℝ) :
    HasDerivAt (washState i x r v)
      (factoredDrift (0,0,0,0,washState i x r v t)) t := by
  apply hasDerivAt_pi.mpr
  intro c
  rcases c with ⟨j,k⟩ | (j | (⟨j,d,s⟩ | ⟨j,l⟩))
  · rw [washState,reference_drift_relation]
    exact hasDerivAt_const t (0:ℝ)
  · rw [washState,reference_drift_blank_activity]
    by_cases hj : j=i
    · simpa [hj,washState,referenceState] using residualX_deriv x t
    · simpa [hj,washState,referenceState] using hasDerivAt_const t (0:ℝ)
  · cases s
    rw [washState,reference_drift_value]
    by_cases hj : j=i
    · subst j
      by_cases hd : d=0
      · subst d
        convert (finiteWashMultiplier_deriv 1 x r t).const_mul v using 1
        · simp [washState,referenceState]
        · simp only [ite_true,Pi.zero_apply,zero_add]
          simp [Finset.sum_ite_eq']
          ring
      · simp only [hd,ite_false,and_false,mul_zero]
        simpa [washState,referenceState,hd] using hasDerivAt_const t (0:ℝ)
    · simp only [hj,ite_false,mul_zero,zero_mul]
      simpa [washState,referenceState,hj] using hasDerivAt_const t (0:ℝ)
  · cases l
    rw [washState,reference_drift_trace]
    by_cases hj : j=i
    · simpa [hj,washState,referenceState] using residualC_deriv x r t
    · simpa [hj,washState,referenceState] using hasDerivAt_const t (0:ℝ)

theorem trainingState_continuous (i : Content) (hi : i<2) (K : ℝ) :
    Continuous (trainingState i K) :=
  continuous_iff_continuousAt.mpr (fun t ↦ (trainingState_deriv i hi K t).continuousAt)

theorem washState_continuous (i : Content) (x r v : ℝ) :
    Continuous (washState i x r v) :=
  continuous_iff_continuousAt.mpr (fun t ↦ (washState_deriv i x r v t).continuousAt)

theorem reference_block_equation (s f : ℝ → MindState Content 2 Unit Unit)
    (hf : Continuous f) (hd : ∀ t,HasDerivAt s (f t) t) (t : ℝ) :
    s t=s 0+∫ u in (0:ℝ)..t,f u := by
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ ↦ hd u) (hf.intervalIntegrable 0 t)
  rw [hh]
  abel

theorem trainingState_equation (i : Content) (hi : i<2) (K t : ℝ) :
    trainingState i K t=∫ s in (0:ℝ)..t,
      factoredDrift (0,(fun d ↦ if d=0 then K else 0),singleCue i,0,trainingState i K s) := by
  have hc := trainingState_continuous i hi K
  have hf : Continuous (fun s ↦ factoredDrift
      (0,(fun d ↦ if d=0 then K else 0),singleCue i,0,trainingState i K s)) :=
    factoredDrift_regular.continuous.comp
      (continuous_const.prodMk (continuous_const.prodMk
        (continuous_const.prodMk (continuous_const.prodMk hc))))
  simpa only [trainingState_zero,zero_add] using
    reference_block_equation _ _ hf (trainingState_deriv i hi K) t

theorem washState_equation (i : Content) (x r v t : ℝ) :
    washState i x r v t=washState i x r v 0+∫ s in (0:ℝ)..t,
      factoredDrift (0,0,0,0,washState i x r v s) := by
  have hc := washState_continuous i x r v
  exact reference_block_equation _ _
    (factoredDrift_regular.continuous.comp
      (continuous_const.prodMk (continuous_const.prodMk
        (continuous_const.prodMk (continuous_const.prodMk hc)))))
    (washState_deriv i x r v) t

end
end MindFormal.ReceiptTiming
