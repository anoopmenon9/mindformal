import MindTag
import MindFormal.Run.A617Transaction.Marked

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option maxSynthPendingDepth 12

namespace MindFormal.A617Transaction
noncomputable section
open MeasureTheory ProbabilityTheory GroupsWorld Set
open scoped NNReal

variable {Ω A J X Y : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {G : PrimitiveGroup μ ℱ A N n V Λ J}
  {hB : BrownianFiltration μ ℱ B} (r : PrimitiveGroup.NativeContinuation G hB)

/-- TX1.1: the joint transition is the conditional law of the actual next
context and the first timed V slot in the declared finite response window.
The surrounding record also retains the full state, both clocks, unfinished
pulse, floor push, duration and strict-past returned input. No acquisition
or finite sufficient context is asserted by conditioning on an actual entry.
The second conjunct identifies the mark's first-index interpretation. -/
@[clause "17.10" 4]
theorem result_17_10_4_L619 (L : r.Regulator) (c : r.InputCoding) (H : ℝ≥0) (a : A)
    {enter : Ω → X} {entry : Ω → ℝ≥0} {deadline exit : Ω → WithTop ℝ≥0} {next : Ω → Y}
    (he : Measurable enter) (ha : Measurable entry) (hd : Measurable deadline)
    (hx : Measurable exit) (hn : Measurable next)
    (f : OfferRecord A N n V Λ (Y × ActionSlot (Fin (N a))) → ℝ)
    (hf : StronglyMeasurable f)
    (hi : Integrable (fun ω ↦ f (transactionRecord r L H a entry deadline exit next ω)) μ) :
    (μ[fun ω ↦ f (transactionRecord r L H a entry deadline exit next ω) |
        MeasurableSpace.comap enter inferInstance] =ᵐ[μ]
      fun ω ↦ ∫ z, f z ∂transactionKernel r L c H a enter entry deadline exit next (enter ω)) ∧
    (∀ ω, slotExists (responseSlots r H a entry deadline ω) →
      timedResponse r H a entry deadline ω=
        responseSlots r H a entry deadline ω (slotIndex (responseSlots r H a entry deadline ω)) ∧
      (timedResponse r H a entry deadline ω).2≠Sum.inr () ∧
      ∀ j < slotIndex (responseSlots r H a entry deadline ω),
        (responseSlots r H a entry deadline ω j).2=Sum.inr ()) ∧
    (∀ ω, ¬slotExists (responseSlots r H a entry deadline ω) →
      timedResponse r H a entry deadline ω=emptyActionSlot _) := by
  exact ⟨transaction_conditional r L c H a he ha hd hx hn f hf hi,
    fun _ h ↦ firstSlot_first h,fun _ h ↦ firstSlot_none h⟩

/-- TX1.1: disintegrate the indicator of the NEXT actual native acceptance
through this same marked record. Complete next histories are allowed as
contexts; the entering information is retained. The next response function
is constructed from conditional expectation, rather than supplied as a
desired transition law. Every third output and no-response remains distinct. -/
@[clause "17.10" 5]
theorem result_17_10_5_L619 (L : r.Regulator) (c : r.InputCoding) (H : ℝ≥0) (a : A)
    {enter : Ω → X} {entry : Ω → ℝ≥0} {deadline exit : Ω → WithTop ℝ≥0} {next : Ω → Y}
    (he : Measurable enter) (ha : Measurable entry) (hd : Measurable deadline)
    (hx : Measurable exit) (hn : Measurable next)
    {C : Type*} [MeasurableSpace C]
    (context : OfferRecord A N n V Λ (Y × ActionSlot (Fin (N a))) → C)
    (hc : Measurable context)
    (hinfo : MeasurableSpace.comap enter inferInstance ≤
      MeasurableSpace.comap (fun ω ↦ context (transactionRecord r L H a entry deadline exit next ω)) inferInstance)
    (nextH : ℝ≥0) (nextA : A) (nextEntry : Ω → ℝ≥0)
    (nextDeadline : Ω → WithTop ℝ≥0)
    (hne : Measurable nextEntry) (hnd : Measurable nextDeadline)
    (accept : Fin (N nextA)) :
    let future := {ω | (timedResponse r nextH nextA nextEntry nextDeadline ω).2=Sum.inl accept}.indicator
      (1 : Ω → ℝ)
    Integrable future μ ∧ ∃ response : C → ℝ, StronglyMeasurable response ∧
      (μ[future | MeasurableSpace.comap
        (fun ω ↦ context (transactionRecord r L H a entry deadline exit next ω)) inferInstance] =
        fun ω ↦ response (context (transactionRecord r L H a entry deadline exit next ω))) ∧
      (μ[future | MeasurableSpace.comap enter inferInstance] =ᵐ[μ]
        fun ω ↦ ∫ z, response (context z) ∂transactionKernel r L c H a enter entry deadline exit next (enter ω)) := by
  refine ⟨?_,transaction_disintegration r L c H a he ha hd hx hn context hc _ hinfo⟩
  exact (integrable_const (1 : ℝ)).indicator
    ((measurableSet_singleton (Sum.inl accept)).preimage
      (measurable_timedResponse r nextH nextA hne hnd).snd)

end
end MindFormal.A617Transaction
