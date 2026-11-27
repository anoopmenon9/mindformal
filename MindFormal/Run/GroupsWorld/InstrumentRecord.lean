import MindFormal.Run.GroupsWorld.ReceiptInstruments
import MindFormal.Run.GroupsWorld.OfferConditional
import MindFormal.Run.GroupsWorld.ConditionalJoint
set_option linter.style.header false
set_option maxSynthPendingDepth 12

/-! The actual received stream with its declared point and integral
instruments. Sampling rules read the decoded record, rather than the
private auxiliary code. Each instrument is an explicit output coordinate. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
open MathFin.ItoIntegralL2 (timeMeasure)

abbrev InstrumentRecord (A : Type*) (N n : A → ℕ) (V Λ : A → Type*)
    (Mark I K : Type*) :=
  OfferRecord A N n V Λ Mark × ((I → GroupInput A N) × (K → ℝ))

variable {A : Type*} [Fintype A] {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {Mark I K : Type*} [MeasurableSpace Mark]

def decodeInstruments (input : ℝ≥0 × (ℕ → Bool) → GroupInput A N)
    (entryBefore deadlineClosed : Bool)
    (sample : I → OfferRecord A N n V Λ Mark → ℝ≥0)
    (test : K → ℝ≥0 × GroupInput A N → ℝ) (H : K → ℝ≥0)
    (p : OfferCode A N n V Λ Mark) : InstrumentRecord A N n V Λ Mark I K :=
  (decodeOffer input entryBefore deadlineClosed p,
    (fun i ↦ receiptAt input p (sample i (decodeOffer input entryBefore deadlineClosed p)),
      fun k ↦ receiptIntegral input (test k) (H k) p))

omit [Fintype A] in
theorem measurable_decodeInstruments {input : ℝ≥0 × (ℕ → Bool) → GroupInput A N}
    (hi : Measurable input) (entryBefore deadlineClosed : Bool)
    {sample : I → OfferRecord A N n V Λ Mark → ℝ≥0}
    (hs : ∀ i, Measurable (sample i))
    {test : K → ℝ≥0 × GroupInput A N → ℝ} (ht : ∀ k, Measurable (test k))
    (H : K → ℝ≥0) :
    Measurable (decodeInstruments input entryBefore deadlineClosed sample test H) :=
  (measurable_decodeOffer hi _ _).prodMk
    ((Measurable.of_eval fun i ↦ measurable_receiptSample hi
      ((hs i).comp (measurable_decodeOffer hi _ _))).prodMk
        (Measurable.of_eval fun k ↦ measurable_receiptIntegral hi (ht k) (H k)))

namespace PrimitiveGroup.NativeContinuation
variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Countable J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {G : PrimitiveGroup μ ℱ A N n V Λ J}
  {hB : BrownianFiltration μ ℱ B}

def instrumentRecord (r : NativeContinuation G hB) (L : r.Regulator)
    (entry : Ω → ℝ≥0) (exit : Ω → WithTop ℝ≥0) (marks : Ω → Mark)
    (entryBefore deadlineClosed : Bool)
    (sample : I → OfferRecord A N n V Λ Mark → ℝ≥0)
    (test : K → ℝ≥0 × GroupInput A N → ℝ) (H : K → ℝ≥0) (ω : Ω) :
    InstrumentRecord A N n V Λ Mark I K :=
  (r.offerRecord L entry exit marks entryBefore deadlineClosed ω,
    (fun i ↦ r.rawInput (offerTime (entry ω) (exit ω)
      (sample i (r.offerRecord L entry exit marks entryBefore deadlineClosed ω))) ω,
      fun k ↦ ∫ w in Ioc 0 (H k),
        test k (w, r.rawInput (offerTime (entry ω) (exit ω) w) ω) ∂timeMeasure))

omit [MeasurableSpace Mark] in
theorem decodeInstruments_identifies (r : NativeContinuation G hB) (L : r.Regulator)
    (c : r.InputCoding) (entry : Ω → ℝ≥0) (exit : Ω → WithTop ℝ≥0) (marks : Ω → Mark)
    (entryBefore deadlineClosed : Bool)
    (sample : I → OfferRecord A N n V Λ Mark → ℝ≥0)
    (test : K → ℝ≥0 × GroupInput A N → ℝ) (H : K → ℝ≥0) :
    decodeInstruments c.decode entryBefore deadlineClosed sample test H ∘
        r.offerCode L c entry exit marks =
      r.instrumentRecord L entry exit marks entryBefore deadlineClosed sample test H := by
  funext ω
  have hd := congrFun (r.decodeOffer_identifies L c entry exit marks
    entryBefore deadlineClosed) ω
  dsimp only [Function.comp_apply] at hd
  apply Prod.ext hd
  apply Prod.ext
  · funext i
    change receiptAt c.decode (r.offerCode L c entry exit marks ω)
      (sample i (decodeOffer c.decode entryBefore deadlineClosed
        (r.offerCode L c entry exit marks ω))) = _
    rw [hd]
    exact (c.identifies _ ω).symm
  · funext k
    exact r.receiptIntegral_identifies L c entry exit marks (test k) (H k) ω

theorem measurable_instrumentRecord (r : NativeContinuation G hB) (L : r.Regulator)
    {entry : Ω → ℝ≥0} {exit : Ω → WithTop ℝ≥0} {marks : Ω → Mark}
    (ha : Measurable entry) (hb : Measurable exit) (hm : Measurable marks)
    (entryBefore deadlineClosed : Bool)
    {sample : I → OfferRecord A N n V Λ Mark → ℝ≥0}
    (hs : ∀ i, Measurable (sample i))
    {test : K → ℝ≥0 × GroupInput A N → ℝ} (ht : ∀ k, Measurable (test k))
    (H : K → ℝ≥0) :
    Measurable (r.instrumentRecord L entry exit marks
      entryBefore deadlineClosed sample test H) := by
  let c := Classical.choice r.exists_inputCoding
  rw [← r.decodeInstruments_identifies L c entry exit marks entryBefore deadlineClosed
    sample test H]
  exact (measurable_decodeInstruments c.measurable_decode _ _ hs ht H).comp
    (r.measurable_offerCode L c ha hb hm)

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace Mark] [Nonempty Mark]

def instrumentKernel (r : NativeContinuation G hB) (L : r.Regulator) (c : r.InputCoding)
    (enter : Ω → X) (entry : Ω → ℝ≥0) (exit : Ω → WithTop ℝ≥0) (marks : Ω → Mark)
    (entryBefore deadlineClosed : Bool)
    (sample : I → OfferRecord A N n V Λ Mark → ℝ≥0)
    (test : K → ℝ≥0 × GroupInput A N → ℝ) (H : K → ℝ≥0) :
    Kernel X (InstrumentRecord A N n V Λ Mark I K) :=
  recordKernel μ enter (r.offerCode L c entry exit marks)
    (decodeInstruments c.decode entryBefore deadlineClosed sample test H)

theorem instrumentKernel_probability (r : NativeContinuation G hB) (L : r.Regulator)
    (c : r.InputCoding) (enter : Ω → X) (entry : Ω → ℝ≥0)
    (exit : Ω → WithTop ℝ≥0) (marks : Ω → Mark) (entryBefore deadlineClosed : Bool)
    {sample : I → OfferRecord A N n V Λ Mark → ℝ≥0}
    (hs : ∀ i, Measurable (sample i))
    {test : K → ℝ≥0 × GroupInput A N → ℝ} (ht : ∀ k, Measurable (test k))
    (H : K → ℝ≥0) :
    IsMarkovKernel (r.instrumentKernel L c enter entry exit marks
      entryBefore deadlineClosed sample test H) :=
  recordKernel_probability μ _ _ (measurable_decodeInstruments c.measurable_decode _ _ hs ht H)

theorem instrumentKernel_jointlaw (r : NativeContinuation G hB) (L : r.Regulator)
    (c : r.InputCoding) {enter : Ω → X} {entry : Ω → ℝ≥0}
    {exit : Ω → WithTop ℝ≥0} {marks : Ω → Mark}
    (he : Measurable enter) (ha : Measurable entry) (hb : Measurable exit)
    (hm : Measurable marks) (entryBefore deadlineClosed : Bool)
    {sample : I → OfferRecord A N n V Λ Mark → ℝ≥0}
    (hs : ∀ i, Measurable (sample i))
    {test : K → ℝ≥0 × GroupInput A N → ℝ} (ht : ∀ k, Measurable (test k))
    (H : K → ℝ≥0) :
    (μ.map enter) ⊗ₘ r.instrumentKernel L c enter entry exit marks
        entryBefore deadlineClosed sample test H =
      μ.map (fun ω ↦ (enter ω, r.instrumentRecord L entry exit marks
        entryBefore deadlineClosed sample test H ω)) := by
  have hd := r.decodeInstruments_identifies L c entry exit marks
    entryBefore deadlineClosed sample test H
  unfold instrumentKernel
  rw [recordKernel_jointlaw he (r.measurable_offerCode L c ha hb hm)
    (measurable_decodeInstruments c.measurable_decode entryBefore deadlineClosed hs ht H)]
  congr 1
  funext ω
  exact Prod.ext rfl (congrFun hd ω)

theorem instrumentKernel_conditional_read (r : NativeContinuation G hB) (L : r.Regulator)
    (c : r.InputCoding) {enter : Ω → X} {entry : Ω → ℝ≥0}
    {exit : Ω → WithTop ℝ≥0} {marks : Ω → Mark}
    (he : Measurable enter) (ha : Measurable entry) (hb : Measurable exit)
    (hm : Measurable marks) (entryBefore deadlineClosed : Bool)
    {sample : I → OfferRecord A N n V Λ Mark → ℝ≥0}
    (hs : ∀ i, Measurable (sample i))
    {test : K → ℝ≥0 × GroupInput A N → ℝ} (ht : ∀ k, Measurable (test k))
    (H : K → ℝ≥0) (f : InstrumentRecord A N n V Λ Mark I K → ℝ)
    (hf : StronglyMeasurable f)
    (hi : Integrable (fun ω ↦ f (r.instrumentRecord L entry exit marks
      entryBefore deadlineClosed sample test H ω)) μ) :
    μ[fun ω ↦ f (r.instrumentRecord L entry exit marks entryBefore deadlineClosed sample test H ω) |
      MeasurableSpace.comap enter inferInstance] =ᵐ[μ]
      fun ω ↦ ∫ z, f z ∂r.instrumentKernel L c enter entry exit marks
        entryBefore deadlineClosed sample test H (enter ω) := by
  have hd := r.decodeInstruments_identifies L c entry exit marks
    entryBefore deadlineClosed sample test H
  have heq : (fun ω ↦ f (r.instrumentRecord L entry exit marks
      entryBefore deadlineClosed sample test H ω)) =
      fun ω ↦ f (decodeInstruments c.decode entryBefore deadlineClosed sample test H
        (r.offerCode L c entry exit marks ω)) := congrArg (fun g ↦ f ∘ g) hd.symm
  rw [heq]
  exact recordKernel_conditional_read μ _ _ he (r.measurable_offerCode L c ha hb hm)
    (measurable_decodeInstruments c.measurable_decode _ _ hs ht H) f hf (heq ▸ hi)

end PrimitiveGroup.NativeContinuation
end
end MindFormal.GroupsWorld
