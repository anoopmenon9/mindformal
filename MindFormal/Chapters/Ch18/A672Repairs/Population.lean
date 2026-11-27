import MindTag
import MindFormal.Chapters.Ch18.A641Awareness.Population
import MindFormal.Run.A641Awareness.GazeWindows
import MindFormal.Run.A641Awareness.GazeHorizon
import MindFormal.Run.A641Awareness.TrialPopulation

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.A672Repairs
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory A641Awareness
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- Trial termination is computed from the SAME experiment's first correct V
act. When there is no correct act, the finite-H trial remains open through H.
The uncensored case below separately requires finite identification. -/
def correctTrialStop
    (E : CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB)
    (H : ℝ≥0) (a : A) (correct : Fin (N a)) (ω : Ω) : ℝ≥0 :=
  if (correctTimes E a ω correct).Nonempty then
    (identification E a correct ω).toNNReal else H

structure CountCertificate
    (E : Bool → CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB)
    (H : ℝ≥0) (a : A) (correct : Bool → Fin (N a)) (gaze : Set (Fin (N a)))
    (C : ℝ) where
  K : Bool → Ω → ℕ
  label : (o : Bool) → (ω : Ω) → Fin (K o ω) → Fin (N a)
  center : (o : Bool) → (ω : Ω) → Fin (K o ω) → ℝ
  radius : (o : Bool) → (ω : Ω) → Fin (K o ω) → ℝ
  phase : (o : Bool) → (ω : Ω) → Fin (K o ω) → ℝ
  event : Bool → Set Ω
  measurable : ∀ o,MeasurableSet (event o)
  error : Bool → ℝ
  probability : ∀ o,1-error o ≤ μ.real (event o)
  tests : ∀ o ω,ω ∈ event o → GazeRecordTests (E o)
    (min H (correctTrialStop (E o) H a (correct o) ω)) a ω
      (label o ω) (center o ω) (radius o ω) (phase o ω)
  length : ∀ o ω,(K o ω : ℝ) ≤ C
  actual : ∀ o,Integrable
    (trialGazeCount (E o) H (correctTrialStop (E o) H a (correct o)) a gaze) μ
  reference : ∀ o,Integrable (fun ω ↦ referenceLooks (label o ω) gaze) μ

structure TimeCertificate
    (E : Bool → CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB)
    (H : ℝ≥0) (a : A) (correct : Bool → Fin (N a)) where
  K : Bool → Ω → ℕ
  label : (o : Bool) → (ω : Ω) → Fin (K o ω) → Fin (N a)
  center : (o : Bool) → (ω : Ω) → Fin (K o ω) → ℝ
  radius : (o : Bool) → (ω : Ω) → Fin (K o ω) → ℝ
  phase : (o : Bool) → (ω : Ω) → Fin (K o ω) → ℝ
  q : (o : Bool) → (ω : Ω) → Fin (K o ω)
  event : Bool → Set Ω
  measurable : ∀ o,MeasurableSet (event o)
  error : Bool → ℝ
  bill : Bool → ℝ
  tail : Bool → ℝ
  probability : ∀ o,1-error o ≤ μ.real (event o)
  tests : ∀ o ω,ω ∈ event o → GazeRecordTests (E o) H a ω
    (label o ω) (center o ω) (radius o ω) (phase o ω)
  bill_nonneg : ∀ o,0 ≤ bill o
  lower : ∀ o ω,0 ≤ center o ω (q o ω)-radius o ω (q o ω)
  selected : ∀ o ω,ω ∈ event o → label o ω (q o ω)=correct o
  radius_le : ∀ o ω,radius o ω (q o ω) ≤ bill o
  horizon : ∀ o ω,center o ω (q o ω) ∈ Icc (0:ℝ) H
  exclude : ∀ o ω,ω ∈ event o →
    ∀ t ∈ Ico (0:ℝ) (center o ω (q o ω)-radius o ω (q o ω)),
      GivenHistoryRecords.score (E o).observed H a ω t (correct o) <
        ((E o).observed.member a).reads.actionBar
  finite : ∀ o,∀ᵐ ω ∂μ,(correctTimes (E o) a ω (correct o)).Nonempty
  actual : ∀ o,Integrable (identification (E o) a (correct o)) μ
  reference : ∀ o,Integrable (fun ω ↦ center o ω (q o ω)) μ
  tail_integrable : ∀ o,Integrable
    (fun ω ↦ max (identification (E o) a (correct o) ω-H) 0) μ
  tail_price : ∀ o,(∫ ω,max (identification (E o) a (correct o) ω-H) 0 ∂μ) ≤ tail o

theorem identification_mean_error
    (E : Bool → CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB)
    (H : ℝ≥0) (a : A) (correct : Bool → Fin (N a))
    (T : TimeCertificate E H a correct) (o : Bool) :
    |(∫ ω,identification (E o) a (correct o) ω ∂μ)-
      (∫ ω,T.center o ω (T.q o ω) ∂μ)| ≤ T.bill o+(H:ℝ)*T.error o+T.tail o := by
  have on (ω : Ω) (hω : ω ∈ T.event o) :
      |min (identification (E o) a (correct o) ω) H-T.center o ω (T.q o ω)| ≤ T.bill o := by
    obtain ⟨t,he,_,htm⟩ := GivenHistoryRecords.windows_of_tests (E o).observed H a ω
      (T.label o ω) (T.center o ω) (T.radius o ω) (T.phase o ω) (T.tests o ω hω).windows (T.q o ω)
    rw [T.selected o ω hω] at he
    have hb := identification_bracket (E o) H a ω (correct o) (T.lower o ω)
      ((T.tests o ω hω).windows.hH (T.q o ω))
      ⟨t,⟨by linarith [(abs_le.mp htm).1],by linarith [(abs_le.mp htm).2]⟩,T.q o ω,he⟩
      (T.exclude o ω hω)
    rw [min_eq_left (hb.2.trans ((T.tests o ω hω).windows.hH (T.q o ω)))]
    exact (abs_le.mpr ⟨by linarith [hb.1],by linarith [hb.2]⟩).trans (T.radius_le o ω)
  have hall : ∀ᵐ ω ∂μ,
      |min (identification (E o) a (correct o) ω) H-T.center o ω (T.q o ω)| ≤ (H:ℝ) := by
    filter_upwards [T.finite o] with ω hω
    have hn := identification_nonneg (E o) a (correct o) ω hω
    have hc := T.horizon o ω
    have hm0 : 0 ≤ min (identification (E o) a (correct o) ω) H := le_min hn H.coe_nonneg
    have hmH := min_le_right (identification (E o) a (correct o) ω) (H:ℝ)
    exact abs_le.mpr ⟨by linarith [hc.2],by linarith [hc.1]⟩
  have cap := event_mean_error (T.event o) (T.measurable o) _ _
    ((T.actual o).inf (integrable_const _)) (T.reference o)
    (T.bill_nonneg o) H.coe_nonneg (T.probability o) on hall
  exact uncapped_mean_error _ _ (T.actual o) (T.tail_integrable o) cap (T.tail_price o)

/-- IC1 whole population statement for two conditions of the declared native
trial. V gaze records stop at that experiment's correct selection, including
an open finite-H trial. N_H is the actual common refractory cap. The first
case needs only its bounded count certificate; the uncensored count case
separately pays finite identification and both expected post-H trial tails.
The independent time case uses the same correct-selection definition, native
first-selection windows, errors and both positive-part time tails. Every
strict mean gap is derived; no independence or post-identification gazes. -/
@[clause "21.13" 4]
theorem result_21_13_4_L673
    (E : Bool → CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB)
    (H : ℝ≥0) (a : A) (correct : Bool → Fin (N a)) (gaze : Set (Fin (N a)))
    (θ : ℝ) (refractory : ∀ o,((E o).observed.member a).pause false=θ) :
    let C : ℝ := (1+⌊(H:ℝ)/θ⌋₊ : ℕ)
    (∀ P : CountCertificate E H a correct gaze C,
      let reference := fun o ↦ ∫ ω,referenceLooks (P.label o ω) gaze ∂μ
      (C*(P.error true+P.error false) < reference true-reference false →
        (∫ ω,trialGazeCount (E false) H (correctTrialStop (E false) H a (correct false)) a gaze ω ∂μ) <
          ∫ ω,trialGazeCount (E true) H (correctTrialStop (E true) H a (correct true)) a gaze ω ∂μ) ∧
      (∀ tail : Bool → ℝ,
        (∀ o,∀ᵐ ω ∂μ,(correctTimes (E o) a ω (correct o)).Nonempty) →
        (∀ o,Integrable (trialTotalGazeCount (E o)
          (fun ω ↦ (identification (E o) a (correct o) ω).toNNReal) a gaze) μ) →
        (∀ o,Integrable (trialPostGazeCount (E o) H
          (fun ω ↦ (identification (E o) a (correct o) ω).toNNReal) a gaze) μ) →
        (∀ o,(∫ ω,trialPostGazeCount (E o) H
          (fun ω ↦ (identification (E o) a (correct o) ω).toNNReal) a gaze ω ∂μ) ≤ tail o) →
        C*(P.error true+P.error false)+tail true+tail false < reference true-reference false →
        (∫ ω,trialTotalGazeCount (E false)
          (fun ω ↦ (identification (E false) a (correct false) ω).toNNReal) a gaze ω ∂μ) <
        ∫ ω,trialTotalGazeCount (E true)
          (fun ω ↦ (identification (E true) a (correct true) ω).toNNReal) a gaze ω ∂μ)) ∧
    (∀ T : TimeCertificate E H a correct,
      T.bill true+T.bill false+(H:ℝ)*(T.error true+T.error false)+T.tail true+T.tail false <
        (∫ ω,T.center true ω (T.q true ω) ∂μ)-(∫ ω,T.center false ω (T.q false ω) ∂μ) →
      (∫ ω,identification (E false) a (correct false) ω ∂μ) <
        ∫ ω,identification (E true) a (correct true) ω ∂μ) := by
  dsimp only
  let C : ℝ := (1+⌊(H:ℝ)/θ⌋₊ : ℕ)
  have cap (o : Bool) : (actCountCap (E o) H a : ℝ) ≤ C := by
    simp only [actCountCap,refractory o,C,le_refl]
  constructor
  · intro P
    have hc := result_21_13_4_trials_L645 E H
      (fun o ↦ correctTrialStop (E o) H a (correct o)) a gaze P.K P.label P.center P.radius P.phase
      P.event P.measurable P.error P.probability P.tests C P.length cap P.actual P.reference
    refine ⟨hc.1,?_⟩
    intro tail finite total post price gap
    have stops (o : Bool) : correctTrialStop (E o) H a (correct o) =ᵐ[μ]
        fun ω ↦ (identification (E o) a (correct o) ω).toNNReal := by
      filter_upwards [finite o] with ω hω
      simp only [correctTrialStop,ite_eq_left hω]
    have eqtotal (o : Bool) : trialTotalGazeCount (E o)
        (correctTrialStop (E o) H a (correct o)) a gaze =ᵐ[μ]
        trialTotalGazeCount (E o) (fun ω ↦ (identification (E o) a (correct o) ω).toNNReal) a gaze :=
      (stops o).mono fun _ h ↦ by simp only [trialTotalGazeCount,h]
    have eqpost (o : Bool) : trialPostGazeCount (E o) H
        (correctTrialStop (E o) H a (correct o)) a gaze =ᵐ[μ]
        trialPostGazeCount (E o) H (fun ω ↦ (identification (E o) a (correct o) ω).toNNReal) a gaze :=
      (stops o).mono fun _ h ↦ by simp only [trialPostGazeCount,h]
    have hh := hc.2 tail (fun o ↦ (total o).congr (eqtotal o).symm)
      (fun o ↦ (post o).congr (eqpost o).symm)
      (fun o ↦ by rw [integral_congr_ae (eqpost o)]; exact price o) gap
    simpa only [integral_congr_ae (eqtotal false),integral_congr_ae (eqtotal true)] using hh
  · intro T gap
    apply mean_gap_survives _ _ _ _
      (identification_mean_error E H a correct T true)
      (identification_mean_error E H a correct T false)
    nlinarith only [gap]

end
end MindFormal.A672Repairs
