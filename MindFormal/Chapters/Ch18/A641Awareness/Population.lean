import MindTag
import MindFormal.Run.A641Awareness.GazeWindows
import MindFormal.Run.A641Awareness.GazeHorizon
import MindFormal.Run.A641Awareness.TrialPopulation

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.A641Awareness
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

omit [Fintype A] in
theorem referenceLooks_bounds {a : A} {K : ℕ} (label : Fin K → Fin (N a))
    (gaze : Set (Fin (N a))) : 0 ≤ referenceLooks label gaze ∧ referenceLooks label gaze ≤ K := by
  classical
  constructor
  · exact Nat.cast_nonneg _
  · have h := Finset.card_filter_le (s:=Finset.univ) (p:=fun q : Fin K ↦ label q ∈ gaze)
    simpa only [referenceLooks,Finset.card_univ,Fintype.card_fin] using (Nat.cast_le (α:=ℝ)).mpr h

theorem gaze_population_error
    (E : CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB)
    (H : ℝ≥0) (a : A) (gaze : Set (Fin (N a)))
    (K : Ω → ℕ) (label : (ω : Ω) → Fin (K ω) → Fin (N a))
    (center radius phase : (ω : Ω) → Fin (K ω) → ℝ)
    (S : Set Ω) (hS : MeasurableSet S) {ε C : ℝ}
    (hp : 1-ε ≤ μ.real S)
    (htests : ∀ ω ∈ S,GazeRecordTests E H a ω (label ω) (center ω) (radius ω) (phase ω))
    (hK : ∀ ω,(K ω : ℝ) ≤ C) (hcap : (actCountCap E H a : ℝ) ≤ C)
    (hf : Integrable (gazeCount E H a gaze) μ)
    (hr : Integrable (fun ω ↦ referenceLooks (label ω) gaze) μ) :
    |(∫ ω,gazeCount E H a gaze ω ∂μ)-(∫ ω,referenceLooks (label ω) gaze ∂μ)| ≤ C*ε := by
  have hC : 0 ≤ C := (Nat.cast_nonneg _).trans hcap
  have hon : ∀ ω ∈ S,|gazeCount E H a gaze ω-referenceLooks (label ω) gaze| ≤ (0:ℝ) := by
    intro ω hω
    rw [(gaze_record_tests E H a ω (label ω) (center ω) (radius ω) (phase ω) (htests ω hω)).2.2 gaze]
    simp
  have hall : ∀ᵐ ω ∂μ,|gazeCount E H a gaze ω-referenceLooks (label ω) gaze| ≤ C := by
    apply Filter.Eventually.of_forall
    intro ω
    have hf0 : 0 ≤ gazeCount E H a gaze ω := Nat.cast_nonneg _
    have hfb := (gazeSlots_finite E H a ω gaze).2.trans hcap
    have hrb := referenceLooks_bounds (label ω) gaze
    exact abs_le.mpr ⟨by linarith [hrb.2.trans (hK ω)],by linarith [hrb.1]⟩
  simpa only [zero_add] using event_mean_error S hS _ _ hf hr le_rfl hC hp hon hall

/-- IC1's population price. Finite native score/calendar tests derive the
look records; the actual refractory cap controls failures. Uncensored counts
pay both expected post-H counts, and uncensored identification times pay both
positive-part tails. None of these mean directions follows just from an
ordering on a likely finite event. Gaze labels are V motor acts. -/
@[clause "21.13" 4]
theorem result_21_13_4_L645
    (E : Bool → CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB)
    (H : ℝ≥0) (a : A) (gaze : Set (Fin (N a)))
    (K : Bool → Ω → ℕ) (label : (o : Bool) → (ω : Ω) → Fin (K o ω) → Fin (N a))
    (center radius phase : (o : Bool) → (ω : Ω) → Fin (K o ω) → ℝ)
    (S : Bool → Set Ω) (hS : ∀ o,MeasurableSet (S o)) (ε : Bool → ℝ)
    (hp : ∀ o,1-ε o ≤ μ.real (S o))
    (htests : ∀ o ω,ω ∈ S o →
      GazeRecordTests (E o) H a ω (label o ω) (center o ω) (radius o ω) (phase o ω))
    (C : ℝ) (hK : ∀ o ω,(K o ω : ℝ) ≤ C)
    (hcap : ∀ o,(actCountCap (E o) H a : ℝ) ≤ C)
    (hf : ∀ o,Integrable (gazeCount (E o) H a gaze) μ)
    (hr : ∀ o,Integrable (fun ω ↦ referenceLooks (label o ω) gaze) μ) :
    let reference := fun o ↦ ∫ ω,referenceLooks (label o ω) gaze ∂μ
    (C*(ε true+ε false) < reference true-reference false →
      (∫ ω,gazeCount (E false) H a gaze ω ∂μ) < ∫ ω,gazeCount (E true) H a gaze ω ∂μ) ∧
    (∀ tail : Bool → ℝ,
      (∀ o,∀ᵐ ω ∂μ,(allGazeSlots (E o) a ω gaze).Finite) →
      (∀ o,Integrable (totalGazeCount (E o) a gaze) μ) →
      (∀ o,Integrable (postGazeCount (E o) H a gaze) μ) →
      (∀ o,(∫ ω,postGazeCount (E o) H a gaze ω ∂μ) ≤ tail o) →
      C*(ε true+ε false)+tail true+tail false < reference true-reference false →
      (∫ ω,totalGazeCount (E false) a gaze ω ∂μ) < ∫ ω,totalGazeCount (E true) a gaze ω ∂μ) ∧
    (∀ correct : Bool → Fin (N a),∀ q : (o : Bool) → (ω : Ω) → Fin (K o ω),
      ∀ bt tail : Bool → ℝ,
      (∀ o,0 ≤ bt o) →
      (∀ o ω,0 ≤ center o ω (q o ω)-radius o ω (q o ω)) →
      (∀ o ω,ω ∈ S o → label o ω (q o ω)=correct o) →
      (∀ o ω,radius o ω (q o ω) ≤ bt o) →
      (∀ o ω,center o ω (q o ω) ∈ Icc (0:ℝ) H) →
      (∀ o ω,ω ∈ S o → ∀ t ∈ Ico (0:ℝ) (center o ω (q o ω)-radius o ω (q o ω)),
        GivenHistoryRecords.score (E o).observed H a ω t (correct o) <
          ((E o).observed.member a).reads.actionBar) →
      (∀ o,∀ᵐ ω ∂μ,(correctTimes (E o) a ω (correct o)).Nonempty) →
      (∀ o,Integrable (identification (E o) a (correct o)) μ) →
      (∀ o,Integrable (fun ω ↦ center o ω (q o ω)) μ) →
      (∀ o,Integrable (fun ω ↦ max (identification (E o) a (correct o) ω-H) 0) μ) →
      (∀ o,(∫ ω,max (identification (E o) a (correct o) ω-H) 0 ∂μ) ≤ tail o) →
      bt true+bt false+(H:ℝ)*(ε true+ε false)+tail true+tail false <
        (∫ ω,center true ω (q true ω) ∂μ)-(∫ ω,center false ω (q false ω) ∂μ) →
      (∫ ω,identification (E false) a (correct false) ω ∂μ) <
        ∫ ω,identification (E true) a (correct true) ω ∂μ) := by
  dsimp only
  have err (o) := gaze_population_error (E o) H a gaze (K o) (label o) (center o)
    (radius o) (phase o) (S o) (hS o) (hp o) (htests o) (hK o) (hcap o) (hf o) (hr o)
  refine ⟨?_,?_,?_⟩
  · intro gap
    apply mean_gap_survives _ _ _ _ (err true) (err false)
    nlinarith only [gap]
  · intro tail finite htotal hpost hprice gap
    have error (o : Bool) :
        |(∫ ω,totalGazeCount (E o) a gaze ω ∂μ)-(∫ ω,referenceLooks (label o ω) gaze ∂μ)| ≤
          C*ε o+tail o := by
      have he : totalGazeCount (E o) a gaze =ᵐ[μ]
          fun ω ↦ gazeCount (E o) H a gaze ω+postGazeCount (E o) H a gaze ω := by
        filter_upwards [finite o] with ω hω
        exact gazeCount_decomposition (E o) H a gaze ω hω
      rw [integral_congr_ae he,integral_add (hf o) (hpost o)]
      have hn : 0 ≤ ∫ ω,postGazeCount (E o) H a gaze ω ∂μ :=
        integral_nonneg fun _ ↦ Nat.cast_nonneg _
      calc
        _ ≤ |(∫ ω,gazeCount (E o) H a gaze ω ∂μ)-(∫ ω,referenceLooks (label o ω) gaze ∂μ)|+
            |∫ ω,postGazeCount (E o) H a gaze ω ∂μ| := by
          simpa [sub_eq_add_neg,add_assoc,add_left_comm,add_comm] using
            abs_add_le ((∫ ω,gazeCount (E o) H a gaze ω ∂μ)-(∫ ω,referenceLooks (label o ω) gaze ∂μ))
              (∫ ω,postGazeCount (E o) H a gaze ω ∂μ)
        _ ≤ C*ε o+tail o := by rw [abs_of_nonneg hn];linarith [err o,hprice o]
    apply mean_gap_survives _ _ _ _ (error true) (error false)
    nlinarith only [gap]
  · intro correct q bt tail hbt hlo hlabel hrad href hexclude hfinite ht hi htail hprice gap
    have error (o : Bool) :
        |(∫ ω,identification (E o) a (correct o) ω ∂μ)-(∫ ω,center o ω (q o ω) ∂μ)| ≤
          bt o+(H:ℝ)*ε o+tail o := by
      have on (ω : Ω) (hω : ω ∈ S o) :
          |min (identification (E o) a (correct o) ω) H-center o ω (q o ω)| ≤ bt o := by
        obtain ⟨t,he,_,htm⟩ := GivenHistoryRecords.windows_of_tests (E o).observed H a ω
          (label o ω) (center o ω) (radius o ω) (phase o ω) (htests o ω hω).windows (q o ω)
        rw [hlabel o ω hω] at he
        have hb := identification_bracket (E o) H a ω (correct o) (hlo o ω)
          ((htests o ω hω).windows.hH (q o ω))
          ⟨t,⟨by linarith [(abs_le.mp htm).1],by linarith [(abs_le.mp htm).2]⟩,q o ω,he⟩
          (hexclude o ω hω)
        rw [min_eq_left (hb.2.trans ((htests o ω hω).windows.hH (q o ω)))]
        exact (abs_le.mpr ⟨by linarith [hb.1],by linarith [hb.2]⟩).trans (hrad o ω)
      have hall : ∀ᵐ ω ∂μ,
          |min (identification (E o) a (correct o) ω) H-center o ω (q o ω)| ≤ (H:ℝ) := by
        filter_upwards [hfinite o] with ω hω
        have hn := identification_nonneg (E o) a (correct o) ω hω
        have hc := href o ω
        have hm0 : 0 ≤ min (identification (E o) a (correct o) ω) H := le_min hn H.coe_nonneg
        have hmH := min_le_right (identification (E o) a (correct o) ω) (H:ℝ)
        exact abs_le.mpr ⟨by linarith [hc.2],by linarith [hc.1]⟩
      have cap := event_mean_error (S o) (hS o) _ _ ((ht o).inf (integrable_const _)) (hi o)
        (hbt o) H.coe_nonneg (hp o) on hall
      exact uncapped_mean_error _ _ (ht o) (htail o) cap (hprice o)
    apply mean_gap_survives _ _ _ _ (error true) (error false)
    nlinarith only [gap]


/-- The count part for an arbitrary actual trial endpoint, including the
correct native selection. Primitive full-score tests are evaluated at the
censored endpoint min(H,stop); they derive the complete counted record.
Uncensored trial counts stop at stop and pay the two actual post-H tails.
The response-time part is result_21_13_4_L645 above. -/
@[clause "21.13" 4]
theorem result_21_13_4_trials_L645
    (E : Bool → CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB)
    (H : ℝ≥0) (stop : Bool → Ω → ℝ≥0) (a : A) (gaze : Set (Fin (N a)))
    (K : Bool → Ω → ℕ) (label : (o : Bool) → (ω : Ω) → Fin (K o ω) → Fin (N a))
    (center radius phase : (o : Bool) → (ω : Ω) → Fin (K o ω) → ℝ)
    (S : Bool → Set Ω) (hS : ∀ o,MeasurableSet (S o)) (ε : Bool → ℝ)
    (hp : ∀ o,1-ε o ≤ μ.real (S o))
    (htests : ∀ o ω,ω ∈ S o → GazeRecordTests (E o) (min H (stop o ω)) a ω
      (label o ω) (center o ω) (radius o ω) (phase o ω))
    (C : ℝ) (hK : ∀ o ω,(K o ω : ℝ) ≤ C)
    (hcap : ∀ o,(actCountCap (E o) H a : ℝ) ≤ C)
    (hf : ∀ o,Integrable (trialGazeCount (E o) H (stop o) a gaze) μ)
    (hr : ∀ o,Integrable (fun ω ↦ referenceLooks (label o ω) gaze) μ) :
    let reference := fun o ↦ ∫ ω,referenceLooks (label o ω) gaze ∂μ
    (C*(ε true+ε false) < reference true-reference false →
      (∫ ω,trialGazeCount (E false) H (stop false) a gaze ω ∂μ) <
        ∫ ω,trialGazeCount (E true) H (stop true) a gaze ω ∂μ) ∧
    (∀ tail : Bool → ℝ,
      (∀ o,Integrable (trialTotalGazeCount (E o) (stop o) a gaze) μ) →
      (∀ o,Integrable (trialPostGazeCount (E o) H (stop o) a gaze) μ) →
      (∀ o,(∫ ω,trialPostGazeCount (E o) H (stop o) a gaze ω ∂μ) ≤ tail o) →
      C*(ε true+ε false)+tail true+tail false < reference true-reference false →
      (∫ ω,trialTotalGazeCount (E false) (stop false) a gaze ω ∂μ) <
        ∫ ω,trialTotalGazeCount (E true) (stop true) a gaze ω ∂μ) := by
  dsimp only
  have err (o : Bool) :
      |(∫ ω,trialGazeCount (E o) H (stop o) a gaze ω ∂μ)-
        (∫ ω,referenceLooks (label o ω) gaze ∂μ)| ≤ C*ε o := by
    have hC : 0 ≤ C := (Nat.cast_nonneg _).trans (hcap o)
    have hon : ∀ ω ∈ S o,|trialGazeCount (E o) H (stop o) a gaze ω-
        referenceLooks (label o ω) gaze| ≤ (0:ℝ) := by
      intro ω hω
      rw [trialGazeCount,(gaze_record_tests (E o) _ a ω (label o ω) (center o ω)
        (radius o ω) (phase o ω) (htests o ω hω)).2.2 gaze]
      simp
    have hall : ∀ᵐ ω ∂μ,|trialGazeCount (E o) H (stop o) a gaze ω-
        referenceLooks (label o ω) gaze| ≤ C := by
      apply Filter.Eventually.of_forall
      intro ω
      have hb := (gazeSlots_finite (E o) (min H (stop o ω)) a ω gaze).2
      have hc : (actCountCap (E o) (min H (stop o ω)) a : ℝ) ≤ C :=
        (Nat.cast_le.mpr (actCountCap_mono (E o) (min_le_left H (stop o ω)) a)).trans (hcap o)
      have hrb := referenceLooks_bounds (label o ω) gaze
      change |gazeCount (E o) (min H (stop o ω)) a gaze ω-referenceLooks (label o ω) gaze| ≤ C
      exact abs_le.mpr ⟨by linarith [hrb.2.trans (hK o ω),
        (show 0 ≤ gazeCount (E o) (min H (stop o ω)) a gaze ω from Nat.cast_nonneg _)],
        by linarith [hb.trans hc,hrb.1]⟩
    simpa only [zero_add] using event_mean_error (S o) (hS o) _ _ (hf o) (hr o)
      le_rfl hC (hp o) hon hall
  refine ⟨?_,?_⟩
  · intro gap
    apply mean_gap_survives _ _ _ _ (err true) (err false)
    nlinarith only [gap]
  · intro tail htotal hpost hprice gap
    have error (o : Bool) :
        |(∫ ω,trialTotalGazeCount (E o) (stop o) a gaze ω ∂μ)-
          (∫ ω,referenceLooks (label o ω) gaze ∂μ)| ≤ C*ε o+tail o := by
      have he : trialTotalGazeCount (E o) (stop o) a gaze =
          fun ω ↦ trialGazeCount (E o) H (stop o) a gaze ω+
            trialPostGazeCount (E o) H (stop o) a gaze ω := by
        funext ω
        exact trialGazeCount_decomposition (E o) H (stop o) a gaze ω
      rw [he,integral_add (hf o) (hpost o)]
      have hn : 0 ≤ ∫ ω,trialPostGazeCount (E o) H (stop o) a gaze ω ∂μ :=
        integral_nonneg fun _ ↦ Nat.cast_nonneg _
      calc
        _ ≤ |(∫ ω,trialGazeCount (E o) H (stop o) a gaze ω ∂μ)-
              (∫ ω,referenceLooks (label o ω) gaze ∂μ)|+
            |∫ ω,trialPostGazeCount (E o) H (stop o) a gaze ω ∂μ| := by
          simpa [sub_eq_add_neg,add_assoc,add_left_comm,add_comm] using abs_add_le
            ((∫ ω,trialGazeCount (E o) H (stop o) a gaze ω ∂μ)-
              (∫ ω,referenceLooks (label o ω) gaze ∂μ))
            (∫ ω,trialPostGazeCount (E o) H (stop o) a gaze ω ∂μ)
        _ ≤ C*ε o+tail o := by rw [abs_of_nonneg hn];linarith [err o,hprice o]
    apply mean_gap_survives _ _ _ _ (error true) (error false)
    nlinarith only [gap]

end
end MindFormal.A641Awareness
