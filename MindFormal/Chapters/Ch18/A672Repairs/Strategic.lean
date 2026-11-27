import MindTag
import MindFormal.Run.A672Repairs.StrategicCorner

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A672Repairs
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A641Awareness FiniteDecision GivenHistoryRecords
open scoped NNReal BigOperators

/-- MC1.12, as one connected conditional characterization. Every kernel
below is the actual conditional complete-offer kernel. Its type/message/action
reads implement the displayed prior and mixing, and its operational law is
compared with the prior/strategy/conditional-delivery law, not a free unrelated
benchmark kernel. Utilities retain physical costs, timing and transfers through
the fixed criterion on that full record. The source's equal increasing held
supports and interior requirements derive both native winners for every tested
history/type/deviation using all actual III kinds/horizons and native ties.
The receiver's declared information is exactly the message; utility/information
agreement accompanies both equivalent exactness tests. No learning, stationary
law or calibration-existence claim is made. -/
@[clause "21.11" 27]
theorem result_21_11_27_L673
    {Ω X Mark R Θ M Act A J : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSpace Mark] [StandardBorelSpace Mark] [Nonempty Mark]
    [MeasurableSpace R] [Fintype Θ] [Fintype M] [Fintype Act] [Fintype A]
    [MeasurableSpace Θ] [MeasurableSpace M] [MeasurableSpace Act]
    {N n : A → ℕ} {V Λ : A → Type*}
    [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
    {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
    (E : CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB)
    (code : E.observed.InputCoding) (enter : Ω → X) (entry : Ω → ℝ≥0)
    (exit : Ω → WithTop ℝ≥0) (marks : Ω → Mark) (entryBefore deadlineClosed : Bool)
    (operational : OfferRecord A N n V Λ Mark → R)
    (G : X → StrategicBenchmark Θ M Act) (delivery : X → Kernel (Θ × M × Act) R)
    [∀ x,IsMarkovKernel (delivery x)] (criterion : R → ℝ × ℝ)
    (nativeUtility : OfferRecord A N n V Λ Mark → ℝ × ℝ)
    (nativeInformation : OfferRecord A N n V Λ Mark → M)
    (h : StrategicCorner E code enter entry exit marks entryBefore deadlineClosed operational G delivery criterion) :
    let K := E.observed.offerKernel code enter entry exit marks entryBefore deadlineClosed
    ((μ.map enter) ⊗ₘ K=μ.map (fun ω ↦
      (enter ω,E.observed.offerRecord entry exit marks entryBefore deadlineClosed ω))) ∧
    (∀ x,Probability (choiceWeight (K x) (h.typeLabel ∘ operational))) ∧
    (∀ x m,Probability ((G x).posterior m)) ∧
    (∀ x m,0 < messageMass (choiceWeight (K x) (h.typeLabel ∘ operational))
        (fun θ ↦ choiceWeight (K (h.senderContext x θ)) (h.messageLabel ∘ operational)) m → ∀ θ,
      (G x).posterior m θ=
        choiceWeight (K x) (h.typeLabel ∘ operational) θ*
          choiceWeight (K (h.senderContext x θ)) (h.messageLabel ∘ operational) m/
          messageMass (choiceWeight (K x) (h.typeLabel ∘ operational))
            (fun θ ↦ choiceWeight (K (h.senderContext x θ)) (h.messageLabel ∘ operational)) m) ∧
    (∀ x m,messageMass (G x).prior (G x).sender m=0 → (G x).posterior m=(G x).offPath m) ∧
    (∀ x,
      (((∀ θ,BestReply (choiceWeight (K (h.senderContext x θ)) (h.messageLabel ∘ operational))
            (deliveredSender (G x) (delivery x) criterion θ)) ∧
          (∀ m,BestReply (choiceWeight (K (h.receiverContext x m)) (h.actionLabel ∘ operational))
            (deliveredReceiver (G x) (delivery x) criterion m))) ↔
        ((∀ θ m,0 < (G x).sender θ m → ∀ d,(G x).senderScore θ d ≤ (G x).senderScore θ m) ∧
          (∀ m a,0 < (G x).receiver m a → ∀ d,(G x).receiverScore m d ≤ (G x).receiverScore m a)))) ∧
    (∀ x θ report ω (context : enter ω=h.senderContext x θ) w,
      (∀ m,deliveredSender (G x) (delivery x) criterion θ m ≤ deliveredSender (G x) (delivery x) criterion θ w) →
      (∀ m,deliveredSender (G x) (delivery x) criterion θ m=deliveredSender (G x) (delivery x) criterion θ w →
        (h.senderMenu x θ report ω context).code w ≤ (h.senderMenu x θ report ω context).code m) →
      ∃ t ∈ Ioo (E.observed.release (h.senderMember x θ report) ω false : ℝ) (h.horizon x),
        (search E.observed (h.horizon x) (h.senderMember x θ report) ω 0).event=
          some (t,(h.senderMenu x θ report ω context).code w) ∧
        (E.observed.records (h.horizon x) ω (h.senderMember x θ report) false).val.val 0=
          (t,Sum.inl ((h.senderMenu x θ report ω context).code w)) ∧
        ∀ m,(G x).senderScore θ m ≤ (G x).senderScore θ w) ∧
    (∀ x m deviation ω (context : enter ω=h.receiverContext x m) w,
      (∀ a,deliveredReceiver (G x) (delivery x) criterion m a ≤ deliveredReceiver (G x) (delivery x) criterion m w) →
      (∀ a,deliveredReceiver (G x) (delivery x) criterion m a=deliveredReceiver (G x) (delivery x) criterion m w →
        (h.receiverMenu x m deviation ω context).code w ≤ (h.receiverMenu x m deviation ω context).code a) →
      ∃ t ∈ Ioo (E.observed.release (h.receiverMember x m deviation) ω false : ℝ) (h.horizon x),
        (search E.observed (h.horizon x) (h.receiverMember x m deviation) ω 0).event=
          some (t,(h.receiverMenu x m deviation ω context).code w) ∧
        (E.observed.records (h.horizon x) ω (h.receiverMember x m deviation) false).val.val 0=
          (t,Sum.inl ((h.receiverMenu x m deviation ω context).code w)) ∧
        ∀ a,(G x).receiverScore m a ≤ (G x).receiverScore m w) ∧
    (∀ x,IsProbabilityMeasure ((K x).map operational)) ∧
    (((∀ x,(K x).map operational=strategicDeliveryLaw (G x) (delivery x)) ∧
        (∀ z,nativeUtility z=criterion (operational z) ∧ nativeInformation z=h.messageLabel (operational z))) ↔
      ((∀ x (f : R → ℝ),Measurable f → (∃ C,∀ r,|f r| ≤ C) →
        (∫ r,f r ∂(K x).map operational)=∫ r,f r ∂strategicDeliveryLaw (G x) (delivery x)) ∧
        (∀ z,nativeUtility z=criterion (operational z) ∧ nativeInformation z=h.messageLabel (operational z)))) := by
  let K := E.observed.offerKernel code enter entry exit marks entryBefore deadlineClosed
  let := E.observed.offerKernel_probability code enter entry exit marks entryBefore deadlineClosed
  have hs := h.senderScore E code enter entry exit marks entryBefore deadlineClosed operational G delivery criterion
  have hr := h.receiverScore E code enter entry exit marks entryBefore deadlineClosed operational G delivery criterion
  have hp (x : X) := message_posterior (G x).prior (G x).sender (G x).offPath
    (G x).prior_probability (G x).sender_probability (G x).off_probability
  refine ⟨E.observed.offerKernel_jointlaw code h.enterMeasurable h.entryMeasurable
    h.exitMeasurable h.marksMeasurable entryBefore deadlineClosed,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x
    rw [h.priorMix]
    exact (G x).prior_probability
  · intro x
    exact (hp x).1
  · intro x m
    simpa only [K,h.priorMix,h.senderMix,StrategicBenchmark.posterior] using (hp x).2.1 m
  · intro x
    exact (hp x).2.2.1
  · intro x
    simpa only [K,h.senderMix,h.receiverMix,hs,hr] using strategic_support_iff (G x)
  · intro x θ report ω context w hw ht
    obtain ⟨t,hi,he,hrec,hmax⟩ := (h.senderMenu x θ report ω context).winner w hw ht
    refine ⟨t,hi,he,hrec,?_⟩
    simpa only [hs] using hmax
  · intro x m deviation ω context w hw ht
    obtain ⟨t,hi,he,hrec,hmax⟩ := (h.receiverMenu x m deviation ω context).winner w hw ht
    refine ⟨t,hi,he,hrec,?_⟩
    simpa only [hr] using hmax
  · intro x
    exact (Measure.isProbabilityMeasure_map_iff h.operationalMeasurable.aemeasurable).mpr inferInstance
  · constructor
    · rintro ⟨he,ha⟩
      exact ⟨fun x ↦ (record_eq_iff_bounded_scores _ _).mp (he x),ha⟩
    · rintro ⟨he,ha⟩
      exact ⟨fun x ↦ (record_eq_iff_bounded_scores _ _).mpr (he x),ha⟩

end
end MindFormal.A672Repairs
