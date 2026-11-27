import MindFormal.Run.GroupsWorld.InstrumentRecord
import MindFormal.Run.GroupsWorld.CompleteRecord
set_option linter.style.header false
set_option maxSynthPendingDepth 12

/-! Point and integral instruments for either native experiment route.
The samples use the decoded actual record and retain singleton-time values;
auxiliary coding bits never enter the conditioning variable. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
open MathFin.ItoIntegralL2 (timeMeasure)

variable {A : Type*} [Fintype A] {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {Mark I K : Type*} [MeasurableSpace Mark]

namespace ObservedContinuation
variable {Ω J : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

omit [MeasurableSpace Mark] in
theorem receiptSample_identifies (r : ObservedContinuation μ ℱ A N n V Λ J)
    (c : r.InputCoding) (entry : Ω → ℝ≥0) (exit : Ω → WithTop ℝ≥0) (marks : Ω → Mark)
    (sample : OfferCode A N n V Λ Mark → ℝ≥0) (ω : Ω) :
    receiptAt c.decode (r.offerCode c entry exit marks ω)
        (sample (r.offerCode c entry exit marks ω)) =
      r.input (offerTime (entry ω) (exit ω)
        (sample (r.offerCode c entry exit marks ω))) ω :=
  (c.identifies _ ω).symm

omit [MeasurableSpace Mark] in
theorem receiptIntegral_identifies (r : ObservedContinuation μ ℱ A N n V Λ J)
    (c : r.InputCoding) (entry : Ω → ℝ≥0) (exit : Ω → WithTop ℝ≥0) (marks : Ω → Mark)
    (test : ℝ≥0 × GroupInput A N → ℝ) (H : ℝ≥0) (ω : Ω) :
    receiptIntegral c.decode test H (r.offerCode c entry exit marks ω) =
      ∫ w in Ioc 0 H, test (w, r.input (offerTime (entry ω) (exit ω) w) ω) ∂timeMeasure := by
  unfold receiptIntegral
  congr 1
  funext w
  rw [r.receiptSample_identifies c entry exit marks (fun _ ↦ w) ω]


def instrumentRecord (r : ObservedContinuation μ ℱ A N n V Λ J)
    (entry : Ω → ℝ≥0) (exit : Ω → WithTop ℝ≥0) (marks : Ω → Mark)
    (entryBefore deadlineClosed : Bool)
    (sample : I → OfferRecord A N n V Λ Mark → ℝ≥0)
    (test : K → ℝ≥0 × GroupInput A N → ℝ) (H : K → ℝ≥0) (ω : Ω) :
    InstrumentRecord A N n V Λ Mark I K :=
  (r.offerRecord entry exit marks entryBefore deadlineClosed ω,
    (fun i ↦ r.input (offerTime (entry ω) (exit ω)
      (sample i (r.offerRecord entry exit marks entryBefore deadlineClosed ω))) ω,
      fun k ↦ ∫ w in Ioc 0 (H k),
        test k (w, r.input (offerTime (entry ω) (exit ω) w) ω) ∂timeMeasure))

omit [MeasurableSpace Mark] in
theorem decodeInstruments_identifies (r : ObservedContinuation μ ℱ A N n V Λ J)
    (c : r.InputCoding) (entry : Ω → ℝ≥0) (exit : Ω → WithTop ℝ≥0) (marks : Ω → Mark)
    (entryBefore deadlineClosed : Bool)
    (sample : I → OfferRecord A N n V Λ Mark → ℝ≥0)
    (test : K → ℝ≥0 × GroupInput A N → ℝ) (H : K → ℝ≥0) :
    decodeInstruments c.decode entryBefore deadlineClosed sample test H ∘
        r.offerCode c entry exit marks =
      r.instrumentRecord entry exit marks entryBefore deadlineClosed sample test H := by
  funext ω
  have hd := congrFun (r.decodeOffer_identifies c entry exit marks
    entryBefore deadlineClosed) ω
  dsimp only [Function.comp_apply] at hd
  apply Prod.ext hd
  apply Prod.ext
  · funext i
    change receiptAt c.decode (r.offerCode c entry exit marks ω)
      (sample i (decodeOffer c.decode entryBefore deadlineClosed
        (r.offerCode c entry exit marks ω))) = _
    rw [hd]
    exact (c.identifies _ ω).symm
  · funext k
    exact r.receiptIntegral_identifies c entry exit marks (test k) (H k) ω

theorem measurable_instrumentRecord (r : ObservedContinuation μ ℱ A N n V Λ J)
    {entry : Ω → ℝ≥0} {exit : Ω → WithTop ℝ≥0} {marks : Ω → Mark}
    (ha : Measurable entry) (hb : Measurable exit) (hm : Measurable marks)
    (entryBefore deadlineClosed : Bool)
    {sample : I → OfferRecord A N n V Λ Mark → ℝ≥0}
    (hs : ∀ i, Measurable (sample i))
    {test : K → ℝ≥0 × GroupInput A N → ℝ} (ht : ∀ k, Measurable (test k))
    (H : K → ℝ≥0) :
    Measurable (r.instrumentRecord entry exit marks
      entryBefore deadlineClosed sample test H) := by
  let c := Classical.choice r.exists_inputCoding
  rw [← r.decodeInstruments_identifies c entry exit marks entryBefore deadlineClosed
    sample test H]
  exact (measurable_decodeInstruments c.measurable_decode _ _ hs ht H).comp
    (r.measurable_offerCode c ha hb hm)

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace Mark] [Nonempty Mark]
  [IsProbabilityMeasure μ]

def instrumentKernel (r : ObservedContinuation μ ℱ A N n V Λ J) (c : r.InputCoding)
    (enter : Ω → X) (entry : Ω → ℝ≥0) (exit : Ω → WithTop ℝ≥0) (marks : Ω → Mark)
    (entryBefore deadlineClosed : Bool)
    (sample : I → OfferRecord A N n V Λ Mark → ℝ≥0)
    (test : K → ℝ≥0 × GroupInput A N → ℝ) (H : K → ℝ≥0) :
    Kernel X (InstrumentRecord A N n V Λ Mark I K) :=
  recordKernel μ enter (r.offerCode c entry exit marks)
    (decodeInstruments c.decode entryBefore deadlineClosed sample test H)

theorem instrumentKernel_probability (r : ObservedContinuation μ ℱ A N n V Λ J)
    (c : r.InputCoding) (enter : Ω → X) (entry : Ω → ℝ≥0)
    (exit : Ω → WithTop ℝ≥0) (marks : Ω → Mark) (entryBefore deadlineClosed : Bool)
    {sample : I → OfferRecord A N n V Λ Mark → ℝ≥0}
    (hs : ∀ i, Measurable (sample i))
    {test : K → ℝ≥0 × GroupInput A N → ℝ} (ht : ∀ k, Measurable (test k))
    (H : K → ℝ≥0) :
    IsMarkovKernel (r.instrumentKernel c enter entry exit marks
      entryBefore deadlineClosed sample test H) :=
  recordKernel_probability μ _ _ (measurable_decodeInstruments c.measurable_decode _ _ hs ht H)

theorem instrumentKernel_jointlaw (r : ObservedContinuation μ ℱ A N n V Λ J)
    (c : r.InputCoding) {enter : Ω → X} {entry : Ω → ℝ≥0}
    {exit : Ω → WithTop ℝ≥0} {marks : Ω → Mark}
    (he : Measurable enter) (ha : Measurable entry) (hb : Measurable exit)
    (hm : Measurable marks) (entryBefore deadlineClosed : Bool)
    {sample : I → OfferRecord A N n V Λ Mark → ℝ≥0}
    (hs : ∀ i, Measurable (sample i))
    {test : K → ℝ≥0 × GroupInput A N → ℝ} (ht : ∀ k, Measurable (test k))
    (H : K → ℝ≥0) :
    (μ.map enter) ⊗ₘ r.instrumentKernel c enter entry exit marks
        entryBefore deadlineClosed sample test H =
      μ.map (fun ω ↦ (enter ω, r.instrumentRecord entry exit marks
        entryBefore deadlineClosed sample test H ω)) := by
  have hd := r.decodeInstruments_identifies c entry exit marks
    entryBefore deadlineClosed sample test H
  unfold instrumentKernel
  rw [recordKernel_jointlaw he (r.measurable_offerCode c ha hb hm)
    (measurable_decodeInstruments c.measurable_decode entryBefore deadlineClosed hs ht H)]
  congr 1
  funext ω
  exact Prod.ext rfl (congrFun hd ω)

theorem instrumentKernel_conditional_read (r : ObservedContinuation μ ℱ A N n V Λ J)
    (c : r.InputCoding) {enter : Ω → X} {entry : Ω → ℝ≥0}
    {exit : Ω → WithTop ℝ≥0} {marks : Ω → Mark}
    (he : Measurable enter) (ha : Measurable entry) (hb : Measurable exit)
    (hm : Measurable marks) (entryBefore deadlineClosed : Bool)
    {sample : I → OfferRecord A N n V Λ Mark → ℝ≥0}
    (hs : ∀ i, Measurable (sample i))
    {test : K → ℝ≥0 × GroupInput A N → ℝ} (ht : ∀ k, Measurable (test k))
    (H : K → ℝ≥0) (f : InstrumentRecord A N n V Λ Mark I K → ℝ)
    (hf : StronglyMeasurable f)
    (hi : Integrable (fun ω ↦ f (r.instrumentRecord entry exit marks
      entryBefore deadlineClosed sample test H ω)) μ) :
    μ[fun ω ↦ f (r.instrumentRecord entry exit marks entryBefore deadlineClosed sample test H ω) |
      MeasurableSpace.comap enter inferInstance] =ᵐ[μ]
      fun ω ↦ ∫ z, f z ∂r.instrumentKernel c enter entry exit marks
        entryBefore deadlineClosed sample test H (enter ω) := by
  have hd := r.decodeInstruments_identifies c entry exit marks
    entryBefore deadlineClosed sample test H
  have heq : (fun ω ↦ f (r.instrumentRecord entry exit marks
      entryBefore deadlineClosed sample test H ω)) =
      fun ω ↦ f (decodeInstruments c.decode entryBefore deadlineClosed sample test H
        (r.offerCode c entry exit marks ω)) := congrArg (fun g ↦ f ∘ g) hd.symm
  rw [heq]
  exact recordKernel_conditional_read μ _ _ he (r.measurable_offerCode c ha hb hm)
    (measurable_decodeInstruments c.measurable_decode _ _ hs ht H) f hf (heq ▸ hi)

end ObservedContinuation
end
end MindFormal.GroupsWorld
