import MindFormal.Run.A617Transaction.FirstSlot
import MindFormal.Run.GroupsWorld.OfferConditional
import Mathlib.MeasureTheory.Function.FactorsThrough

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

def responseSlots (H : ℝ≥0) (a : A) (entry : Ω → ℝ≥0)
    (deadline : Ω → WithTop ℝ≥0) (ω : Ω) : ℕ → ActionSlot (Fin (N a)) :=
  fun j ↦ encounterSlot (entry ω) (deadline ω) true true ((r.records H ω a false).val.val j)

def timedResponse (H : ℝ≥0) (a : A) (entry : Ω → ℝ≥0)
    (deadline : Ω → WithTop ℝ≥0) : Ω → ActionSlot (Fin (N a)) :=
  fun ω ↦ firstSlot (responseSlots r H a entry deadline ω)

theorem measurable_responseSlots (H : ℝ≥0) (a : A)
    {entry : Ω → ℝ≥0} {deadline : Ω → WithTop ℝ≥0}
    (he : Measurable entry) (hd : Measurable deadline) :
    Measurable (responseSlots r H a entry deadline) := by
  apply Measurable.of_eval
  intro j
  have hs := (measurable_windowPrefix a false j).comp
    (measurable_const.prodMk r.measurable_windowCode : Measurable fun ω ↦ (H,r.windowCode ω))
  have ht := (measurable_encounterSlot (C := Fin (N a)) true true).comp ((he.prodMk hd).prodMk hs)
  simpa only [Function.comp_def,responseSlots,r.windowPrefix_identifies] using ht

theorem measurable_timedResponse (H : ℝ≥0) (a : A)
    {entry : Ω → ℝ≥0} {deadline : Ω → WithTop ℝ≥0}
    (he : Measurable entry) (hd : Measurable deadline) :
    Measurable (timedResponse r H a entry deadline) :=
  measurable_firstSlot.comp (measurable_responseSlots r H a he hd)

/-- The extension is the actual next context and the actual first timed V
response. The surrounding offer record retains both native clocks, the full
continuous path, normal push, raw returned input and duration. -/
def transactionKernel (L : r.Regulator) (c : r.InputCoding) (H : ℝ≥0) (a : A)
    (enter : Ω → X) (entry : Ω → ℝ≥0) (deadline exit : Ω → WithTop ℝ≥0)
    (next : Ω → Y) :=
  r.offerKernel L c enter entry exit
    (fun ω ↦ (next ω,timedResponse r H a entry deadline ω)) true true

def transactionRecord (L : r.Regulator) (H : ℝ≥0) (a : A)
    (entry : Ω → ℝ≥0) (deadline exit : Ω → WithTop ℝ≥0) (next : Ω → Y) :=
  r.offerRecord L entry exit (fun ω ↦ (next ω,timedResponse r H a entry deadline ω)) true true

theorem transaction_conditional (L : r.Regulator) (c : r.InputCoding) (H : ℝ≥0) (a : A)
    {enter : Ω → X} {entry : Ω → ℝ≥0} {deadline exit : Ω → WithTop ℝ≥0} {next : Ω → Y}
    (he : Measurable enter) (ha : Measurable entry) (hd : Measurable deadline)
    (hx : Measurable exit) (hn : Measurable next)
    (f : OfferRecord A N n V Λ (Y × ActionSlot (Fin (N a))) → ℝ)
    (hf : StronglyMeasurable f)
    (hi : Integrable (fun ω ↦ f (transactionRecord r L H a entry deadline exit next ω)) μ) :
    μ[fun ω ↦ f (transactionRecord r L H a entry deadline exit next ω) |
      MeasurableSpace.comap enter inferInstance] =ᵐ[μ]
      fun ω ↦ ∫ z, f z ∂transactionKernel r L c H a enter entry deadline exit next (enter ω) :=
  r.offerKernel_conditional_read L c he ha hx
    (hn.prodMk (measurable_timedResponse r H a ha hd)) true true f hf hi

/-- Disintegration through the very same actual marked record. The next
context may be a nonstandard Borel complete history. Its conditional response
is constructed by conditional expectation and measurable factorization; it
is not a supplied transition or an independently redrawn response. -/
theorem transaction_disintegration (L : r.Regulator) (c : r.InputCoding) (H : ℝ≥0) (a : A)
    {enter : Ω → X} {entry : Ω → ℝ≥0} {deadline exit : Ω → WithTop ℝ≥0} {next : Ω → Y}
    (he : Measurable enter) (ha : Measurable entry) (hd : Measurable deadline)
    (hx : Measurable exit) (hn : Measurable next)
    {C : Type*} [MeasurableSpace C]
    (context : OfferRecord A N n V Λ (Y × ActionSlot (Fin (N a))) → C)
    (hc : Measurable context) (future : Ω → ℝ)
    (hinfo : MeasurableSpace.comap enter inferInstance ≤
      MeasurableSpace.comap (fun ω ↦ context (transactionRecord r L H a entry deadline exit next ω)) inferInstance) :
    ∃ response : C → ℝ, StronglyMeasurable response ∧
      (μ[future | MeasurableSpace.comap
        (fun ω ↦ context (transactionRecord r L H a entry deadline exit next ω)) inferInstance] =
        fun ω ↦ response (context (transactionRecord r L H a entry deadline exit next ω))) ∧
      (μ[future | MeasurableSpace.comap enter inferInstance] =ᵐ[μ]
        fun ω ↦ ∫ z, response (context z) ∂transactionKernel r L c H a enter entry deadline exit next (enter ω)) := by
  let receipt := transactionRecord r L H a entry deadline exit next
  have hr : Measurable receipt := r.measurable_offerRecord L ha hx
    (hn.prodMk (measurable_timedResponse r H a ha hd)) true true
  let nextContext := fun ω ↦ context (receipt ω)
  have hnext : Measurable nextContext := hc.comp hr
  obtain ⟨response,hresponse,hfactor⟩ :=
    (stronglyMeasurable_condExp (μ := μ) (f := future)
      (m := MeasurableSpace.comap nextContext inferInstance)).exists_eq_measurable_comp
  have hfactor' : μ[future | MeasurableSpace.comap nextContext inferInstance]=
      fun ω ↦ response (nextContext ω) := hfactor
  have hri : Integrable (fun ω ↦ response (nextContext ω)) μ := by
    rw [←hfactor']
    exact integrable_condExp
  have hb := transaction_conditional r L c H a he ha hd hx hn
    (fun z ↦ response (context z)) (hresponse.comp_measurable hc) hri
  have ht := condExp_condExp_of_le (μ := μ) (f := future) hinfo hnext.comap_le
  rw [hfactor'] at ht
  refine ⟨response,hresponse,hfactor',?_⟩
  exact ht.symm.trans hb

end
end MindFormal.A617Transaction
