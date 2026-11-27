import MindFormal.Example.ReceiptTiming.TrainingBlocks

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceiptTiming
noncomputable section
open Set MeasureTheory
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def acquisitionState (x r W : ℝ) (v : ℝ → Fin 2 → ℝ) (t : ℝ) :
    MindState Content 2 Unit Unit :=
  referenceState
    (fun j ↦ if j=a then trainingX t else if j=b then residualX x (W+t) else 0)
    (fun j ↦ if j=a then trainingC t else if j=b then residualC x r (W+t) else 0)
    (fun j d ↦ if d=0 then (if j=a then v t 0 else if j=b then v t 1 else 0) else 0)

theorem acquisitionState_continuous (x r W : ℝ) (v : ℝ → Fin 2 → ℝ)
    (hv : Continuous v) : Continuous (acquisitionState x r W v) := by
  apply referenceState_continuous
  · apply continuous_pi
    intro j
    split_ifs <;> (try unfold trainingX) <;> (try unfold residualX) <;> fun_prop
  · apply continuous_pi
    intro j
    split_ifs <;> (try unfold trainingC) <;> (try unfold residualC) <;> fun_prop
  · apply continuous_pi
    intro j
    apply continuous_pi
    intro d
    split_ifs <;> fun_prop

theorem acquisitionState_value_drift (x r W K t : ℝ) (v : ℝ → Fin 2 → ℝ)
    (i : Content) (d : Fin 2) :
    factoredDrift (0,(fun d ↦ if d=0 then K else 0),singleCue a,0,
      acquisitionState x r W v t) (.inr (.inr (.inl (i,d,()))))=
      if d=0 then
        (if i=a then matrixApply (acquisitionMatrix x r W t) (v t) 0+
          acquisitionForcing x r W K t 0
        else if i=b then matrixApply (acquisitionMatrix x r W t) (v t) 1+
          acquisitionForcing x r W K t 1 else 0) else 0 := by
  rw [acquisitionState,reference_drift_value]
  fin_cases i <;> fin_cases d <;>
    norm_num [a,b,matrixApply,acquisitionMatrix,contentTransport,acquisitionC,
      acquisitionCp,acquisitionForcing,Fin.sum_univ_two,Fin.sum_univ_succ] <;> ring

theorem acquisitionState_deriv {A : ℝ} (x r W K : ℝ)
    (v : ℝ → Fin 2 → ℝ)
    (hd : ∀ t ∈ Ioo 0 A,∀ i,HasDerivAt (fun t ↦ v t i)
      (matrixApply (acquisitionMatrix x r W t) (v t) i+
        acquisitionForcing x r W K t i) t)
    (t : ℝ) (ht : t ∈ Ioo 0 A) :
    HasDerivAt (acquisitionState x r W v)
      (factoredDrift (0,(fun d ↦ if d=0 then K else 0),singleCue a,0,
        acquisitionState x r W v t)) t := by
  have hXd : HasDerivAt (fun t ↦ residualX x (W+t)) (-residualX x (W+t)) t := by
    convert (residualX_deriv x (W+t)).comp t ((hasDerivAt_id t).const_add W) using 1 <;>
      simp [Function.comp_def]
  have hCd : HasDerivAt (fun t ↦ residualC x r (W+t))
      (residualX x (W+t)-residualC x r (W+t)) t := by
    convert (residualC_deriv x r (W+t)).comp t ((hasDerivAt_id t).const_add W) using 1 <;>
      simp [Function.comp_def]
  apply hasDerivAt_pi.mpr
  intro c
  rcases c with ⟨i,j⟩ | (i | (⟨i,d,s⟩ | ⟨i,l⟩))
  · rw [acquisitionState,reference_drift_relation]
    exact hasDerivAt_const t (0:ℝ)
  · rw [acquisitionState,reference_drift_activity _ _ _ _ a i (by decide)]
    by_cases ha : i=a
    · simpa [acquisitionState,referenceState,ha] using trainingX_deriv t
    · by_cases hb : i=b
      · simpa [acquisitionState,referenceState,ha,hb,a,b] using hXd
      · simpa [acquisitionState,referenceState,ha,hb] using hasDerivAt_const t (0:ℝ)
  · cases s
    rw [acquisitionState_value_drift]
    by_cases hd0 : d=0
    · by_cases ha : i=a
      · simpa [acquisitionState,referenceState,hd0,ha] using hd t ht 0
      · by_cases hb : i=b
        · simpa [acquisitionState,referenceState,hd0,ha,hb,a,b] using hd t ht 1
        · simpa [acquisitionState,referenceState,hd0,ha,hb] using hasDerivAt_const t (0:ℝ)
    · simpa [acquisitionState,referenceState,hd0] using hasDerivAt_const t (0:ℝ)
  · cases l
    rw [acquisitionState,reference_drift_trace]
    by_cases ha : i=a
    · simpa [acquisitionState,referenceState,ha] using trainingC_deriv t
    · by_cases hb : i=b
      · simpa [acquisitionState,referenceState,ha,hb,a,b] using hCd
      · simpa [acquisitionState,referenceState,ha,hb] using hasDerivAt_const t (0:ℝ)

theorem wash_acquisition_match (x r W K bank : ℝ) (v : ℝ → Fin 2 → ℝ)
    (hv0 : v 0=acquisitionReference K bank 0)
    (hbank : bank=K*finiteWashMultiplier 1 x r W) :
    washState b x r K W=acquisitionState x r W v 0 := by
  ext c
  have hv00 : v 0 0=0 := by
    rw [hv0]
    norm_num [acquisitionReference,trainingValue,scalarSolution]
  have hv01 : v 0 1=bank := by rw [hv0]; norm_num [acquisitionReference]
  rcases c with ij | (i | (⟨i,d,s⟩ | ⟨i,l⟩))
  · simp [washState,acquisitionState,referenceState]
  · fin_cases i <;> norm_num [washState,acquisitionState,referenceState,trainingX,a,b]
  · cases s
    fin_cases i <;> fin_cases d <;>
      norm_num [washState,acquisitionState,referenceState,hv00,hv01,hbank,a,b]
  · cases l
    fin_cases i <;> norm_num [washState,acquisitionState,referenceState,trainingC,a,b]

theorem acquisitionState_equation {A : ℝ} (_hA : 0 ≤ A) (x r W K : ℝ)
    (v : ℝ → Fin 2 → ℝ) (hv : Continuous v)
    (hd : ∀ t ∈ Ioo 0 A,∀ i,HasDerivAt (fun t ↦ v t i)
      (matrixApply (acquisitionMatrix x r W t) (v t) i+
        acquisitionForcing x r W K t i) t) :
    ∀ t ∈ Icc 0 A,acquisitionState x r W v t=acquisitionState x r W v 0+
      ∫ s in (0:ℝ)..t,factoredDrift (0,(fun d ↦ if d=0 then K else 0),
        singleCue a,0,acquisitionState x r W v s) := by
  have hs := acquisitionState_continuous x r W v hv
  have hf : Continuous (fun s ↦ factoredDrift
      (0,(fun d ↦ if d=0 then K else 0),singleCue a,0,acquisitionState x r W v s)) :=
    factoredDrift_regular.continuous.comp
      (continuous_const.prodMk (continuous_const.prodMk
        (continuous_const.prodMk (continuous_const.prodMk hs))))
  intro t ht
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hs.continuousOn
    (fun s hs ↦ acquisitionState_deriv x r W K v hd s ⟨hs.1,hs.2.trans_le ht.2⟩)
    (hf.intervalIntegrable 0 t)
  rw [hi]
  abel

end
end MindFormal.ReceiptTiming
