import MindTag
import MindFormal.Tools.A641Awareness.Strategic
import MindFormal.Run.GivenHistoryRecords.Windows

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A641Awareness
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld FiniteDecision
open scoped NNReal BigOperators

/-- MC1.12 at its declared fixed-information, fixed-utility hold. The
entering variable X contains the complete tested history, type and deviation;
the native conditional kernel is computed from the complete offer record.
The operational record includes message, response and scored delivery, and
its measurable read may retain timing and evidence. Every allowed physical
code/response route has full native score, rival and calendar tests; their
actual events are derived. Utility scores include true physical costs and
deliveries. Calibration of these scores to the full native value bank and
read is part of the declared corner, not inferred from stationarity.
This kernel criterion is complemented below by the explicit full-value/read
calibration that implements the finite benchmark choices. The conclusion gives Bayes at positive messages, supplied off-path beliefs,
all mixed-deviation inequalities, and all-history operational exactness iff
every bounded measurable operational score agrees. This is a conditional
characterization and asserts no acquisition or equilibrium-existence claim. -/
@[clause "21.11" 27]
theorem result_21_11_27_L645
    {Ω X Mark R Θ M Act Route A J : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSpace Mark] [StandardBorelSpace Mark] [Nonempty Mark]
    [MeasurableSpace R] [Fintype Θ] [Fintype M] [Fintype Act] [Fintype A]
    {N n : A → ℕ} {V Λ : A → Type*}
    [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
    {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (code : E.observed.InputCoding) (enter : Ω → X) (entry : Ω → ℝ≥0)
    (exit : Ω → WithTop ℝ≥0) (marks : Ω → Mark)
    (entryBefore deadlineClosed : Bool)
    (operational : OfferRecord A N n V Λ Mark → R) (hop : Measurable operational)
    (benchmark : Kernel X R) [IsMarkovKernel benchmark]
    (G : StrategicBenchmark Θ M Act)
    (H : ℝ≥0) (member : Route → A) (label : (r : Route) → Fin 1 → Fin (N (member r)))
    (center radius phase : Route → Fin 1 → ℝ)
    (tests : ∀ ω r, GivenHistoryRecords.WindowTests E.observed H (member r) ω
      (label r) (center r) (radius r) (phase r)) :
    (∀ ω r, ∃ t,
      (GivenHistoryRecords.search E.observed H (member r) ω 0).event = some (t,label r 0) ∧
      (E.observed.records H ω (member r) false).val.val 0 = (t,Sum.inl (label r 0)) ∧
      |t-center r 0| ≤ radius r 0) ∧
    (∀ m, Probability (G.posterior m)) ∧
    (∀ m, 0 < messageMass G.prior G.sender m → ∀ θ,
      G.posterior m θ = G.prior θ * G.sender θ m / messageMass G.prior G.sender m) ∧
    (∀ m, messageMass G.prior G.sender m = 0 → G.posterior m = G.offPath m) ∧
    (((∀ θ, BestReply (G.sender θ) (G.senderScore θ)) ∧
        (∀ m, BestReply (G.receiver m) (G.receiverScore m))) ↔
      ((∀ θ m, 0 < G.sender θ m → ∀ d, G.senderScore θ d ≤ G.senderScore θ m) ∧
        (∀ m a, 0 < G.receiver m a → ∀ d, G.receiverScore m d ≤ G.receiverScore m a))) ∧
    (∀ x, IsProbabilityMeasure ((E.observed.offerKernel code enter entry exit marks
      entryBefore deadlineClosed x).map operational)) ∧
    ((∀ x, (E.observed.offerKernel code enter entry exit marks entryBefore deadlineClosed x).map
        operational = benchmark x) ↔
      ∀ x (f : R → ℝ), Measurable f → (∃ C, ∀ r, |f r| ≤ C) →
        (∫ r, f r ∂(E.observed.offerKernel code enter entry exit marks
          entryBefore deadlineClosed x).map operational) = ∫ r, f r ∂benchmark x) := by
  let := E.observed.offerKernel_probability code enter entry exit marks entryBefore deadlineClosed
  have hp := message_posterior G.prior G.sender G.offPath
    G.prior_probability G.sender_probability G.off_probability
  refine ⟨?_,hp.1,hp.2.1,hp.2.2.1,strategic_support_iff G,?_,?_⟩
  · intro ω r
    simpa only [Fin.val_zero] using GivenHistoryRecords.windows_of_tests E.observed H
      (member r) ω (label r) (center r) (radius r) (phase r) (tests ω r) 0
  · intro x
    exact (Measure.isProbabilityMeasure_map_iff hop.aemeasurable).mpr inferInstance
  · constructor
    · intro h x f hf hb
      exact (record_eq_iff_bounded_scores _ _).mp (h x) f hf hb
    · intro h x
      exact (record_eq_iff_bounded_scores _ _).mpr (h x)


/-- Exact held race calibration checked against the actual native score,
whose argument includes the entire vector-value bank. The common activity
trajectory and positive utility scale are the printed strategic-corner
holds. A native event is derived from full score and calendar tests. -/
theorem calibrated_native_choice
    {Ω A J Menu : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
    {N n : A → ℕ} {V Λ : A → Type*}
    [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
    {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (H : ℝ≥0) (a : A) (ω : Ω) (code : Menu → Fin (N a))
    (utility : Menu → ℝ) (commonActivity : ℝ → ℝ) {scale : ℝ} (hs : 0 < scale)
    (outputs : ∀ m, (E.observed.member a).reads.outputs (code m) = true)
    (calibration : ∀ t ∈ Icc (0 : ℝ) H, ∀ m,
      GivenHistoryRecords.score E.observed H a ω t (code m) = commonActivity t + scale * utility m)
    (chosen : Menu) (center radius phase : Fin 1 → ℝ)
    (tests : GivenHistoryRecords.WindowTests E.observed H a ω
      (fun _ : Fin 1 ↦ code chosen) center radius phase) :
    ∃ t, (GivenHistoryRecords.search E.observed H a ω 0).event = some (t,code chosen) ∧
      (E.observed.records H ω a false).val.val 0 = (t,Sum.inl (code chosen)) ∧
      |t-center 0| ≤ radius 0 ∧ ∀ m, utility m ≤ utility chosen := by
  obtain ⟨t,he,hr,ht⟩ := GivenHistoryRecords.windows_of_tests E.observed H a ω
    (fun _ : Fin 1 ↦ code chosen) center radius phase tests 0
  have ha := (GivenHistoryRecords.search E.observed H a ω 0).attained t (code chosen) he
  have ht0 : 0 ≤ t := by
    rw [GivenHistoryRecords.initial_release] at ha
    exact (E.observed.release a ω false).coe_nonneg.trans ha.1
  have hw : (E.observed.member a).reads.actionBar ≤
      GivenHistoryRecords.score E.observed H a ω t (code chosen) := by
    have hh := ha.2.2
    simp only [GivenHistoryRecords.guard_eq,outputs chosen,ite_true] at hh
    linarith
  refine ⟨t,he,hr,ht,?_⟩
  intro m
  have hb : GivenHistoryRecords.score E.observed H a ω t (code m) ≤
      GivenHistoryRecords.score E.observed H a ω t (code chosen) := by
    by_cases hh : (E.observed.member a).reads.actionBar ≤
        GivenHistoryRecords.score E.observed H a ω t (code m)
    · apply (GivenHistoryRecords.search E.observed H a ω 0).maximal t (code chosen) he (code m)
      simp only [GivenHistoryRecords.guard_eq,outputs m,ite_true]
      linarith
    · exact (lt_of_not_ge hh).le.trans hw
  rw [calibration t ⟨ht0,ha.2.1⟩ m,calibration t ⟨ht0,ha.2.1⟩ chosen] at hb
  nlinarith

/-- MC1.12's acquired-route and utility-to-full-value/read calibration.
Applied at every tested history, type and deviation, with the all-history
operational kernel criterion above, this supplies the content/exactness
conditions. Each side's actual first eligible native choice is proved and
maximizes its complete delivered, true-cost benchmark score. -/
@[clause "21.11" 27]
theorem result_21_11_27_value_read_L645
    {Ω A J Θ M Act : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
    [Fintype Θ] [Fintype M] [Fintype Act]
    {N n : A → ℕ} {V Λ : A → Type*}
    [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
    {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (G : StrategicBenchmark Θ M Act) (θ : Θ) (message : M) (response : Act)
    (H : ℝ≥0) (sender receiver : A) (ω : Ω)
    (word : M → Fin (N sender)) (act : Act → Fin (N receiver))
    (senderActivity receiverActivity : ℝ → ℝ) {senderScale receiverScale : ℝ}
    (hs : 0 < senderScale) (hr : 0 < receiverScale)
    (wordOutput : ∀ m, (E.observed.member sender).reads.outputs (word m) = true)
    (actOutput : ∀ a, (E.observed.member receiver).reads.outputs (act a) = true)
    (senderCalibration : ∀ t ∈ Icc (0 : ℝ) H, ∀ m,
      GivenHistoryRecords.score E.observed H sender ω t (word m) =
        senderActivity t + senderScale * G.senderScore θ m)
    (receiverCalibration : ∀ t ∈ Icc (0 : ℝ) H, ∀ a,
      GivenHistoryRecords.score E.observed H receiver ω t (act a) =
        receiverActivity t + receiverScale * G.receiverScore message a)
    (sc sr sp rc rr rp : Fin 1 → ℝ)
    (senderRoute : GivenHistoryRecords.WindowTests E.observed H sender ω
      (fun _ : Fin 1 ↦ word message) sc sr sp)
    (receiverRoute : GivenHistoryRecords.WindowTests E.observed H receiver ω
      (fun _ : Fin 1 ↦ act response) rc rr rp) :
    (∃ t, (GivenHistoryRecords.search E.observed H sender ω 0).event = some (t,word message) ∧
      (E.observed.records H ω sender false).val.val 0 = (t,Sum.inl (word message)) ∧
      |t-sc 0| ≤ sr 0 ∧ ∀ m, G.senderScore θ m ≤ G.senderScore θ message) ∧
    (∃ t, (GivenHistoryRecords.search E.observed H receiver ω 0).event = some (t,act response) ∧
      (E.observed.records H ω receiver false).val.val 0 = (t,Sum.inl (act response)) ∧
      |t-rc 0| ≤ rr 0 ∧ ∀ a, G.receiverScore message a ≤ G.receiverScore message response) :=
  ⟨calibrated_native_choice E H sender ω word (G.senderScore θ) senderActivity hs
    wordOutput senderCalibration message sc sr sp senderRoute,
   calibrated_native_choice E H receiver ω act (G.receiverScore message) receiverActivity hr
    actOutput receiverCalibration response rc rr rp receiverRoute⟩

end
end MindFormal.A641Awareness
