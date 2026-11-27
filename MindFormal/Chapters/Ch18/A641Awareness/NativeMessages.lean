import MindTag
import MindFormal.Run.GivenHistoryRecords.Native
import MindFormal.Run.A641Awareness.ValueCredit

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A641Awareness
noncomputable section
open MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB)

omit [Fintype J] in
/-- MC1.2. P: the actual sender in the supplied complete encounter.
C: its message is its first eligible native V event after the retained
release; ranking and fixed priority are asserted for all output rivals.
The record slot and next release are consequences of that actual event. -/
@[clause "21.11" 2]
theorem result_21_11_2_L645 (H : ℝ≥0) (a : A) (ω : Ω) (k : ℕ)
    {t : ℝ} {i : Fin (N a)}
    (he : (GivenHistoryRecords.search E.observed H a ω k).event=some (t,i)) :
    GivenHistoryRecords.release E.observed H a ω k ≤ t ∧ t ≤ H ∧
    0 ≤ GivenHistoryRecords.guard E.observed H a ω t i ∧
    (∀ s,GivenHistoryRecords.release E.observed H a ω k ≤ s → s < t →
      ∀ j,GivenHistoryRecords.guard E.observed H a ω s j < 0) ∧
    (∀ j,0 ≤ GivenHistoryRecords.guard E.observed H a ω t j →
      GivenHistoryRecords.score E.observed H a ω t j ≤
        GivenHistoryRecords.score E.observed H a ω t i) ∧
    (∀ j,0 ≤ GivenHistoryRecords.guard E.observed H a ω t j →
      GivenHistoryRecords.score E.observed H a ω t j=
        GivenHistoryRecords.score E.observed H a ω t i → i ≤ j) ∧
    (E.observed.records H ω a false).val.val k=(t,Sum.inl i) ∧
    GivenHistoryRecords.release E.observed H a ω (k+1)=t+(E.observed.member a).pause false := by
  have ha := (GivenHistoryRecords.search E.observed H a ω k).attained t i he
  exact ⟨ha.1,ha.2.1,ha.2.2,
    (GivenHistoryRecords.search E.observed H a ω k).earliest t i he,
    (GivenHistoryRecords.search E.observed H a ω k).maximal t i he,
    (GivenHistoryRecords.search E.observed H a ω k).priority t i he,
    by rw [GivenHistoryRecords.record_slot,he],
    GivenHistoryRecords.next_release E.observed H a ω he⟩

omit [Fintype J] in
/-- MC1.9. P: the sender's actual complete native continuation. H: the
original absence of value walls. C: returned-response credit is integrated
against the sender's own moving trace presence and each learning rate,
with its original innovation retained, for all elements and horizons. -/
@[clause "21.11" 24]
theorem result_21_11_24_L645
    (lower : ∀ a i b v,(E.normal.range a).lower (.inr (.inr (.inl (i,b,v))))=none)
    (upper : ∀ a i b v,(E.normal.range a).upper (.inr (.inr (.inl (i,b,v))))=none) :
    ∀ᵐ ω ∂μ,∀ H : ℝ≥0,∃ k : ℕ,H ≤ (E.equations.window k).time ω ∧
      ∀ a (i : Fin (N a)) (b : Fin (n a)) (v : V a),
      mindValue (E.observed.path a H ω) i b v-mindValue (E.observed.path a 0 ω) i b v=
        (E.observed.member a).η b*(∫ t in (0:ℝ)..(H:ℝ),valueResponse E a ω i b v t)+
          innovation E k a (.inr (.inr (.inl (i,b,v)))) ω H :=
  value_credit E lower upper

section Kernel
variable {X Mark : Type*} [MeasurableSpace X] [MeasurableSpace Mark]
  [StandardBorelSpace Mark] [Nonempty Mark]

omit [Fintype J] in
/-- MC1.1. P: the complete causal pair (or finite group) and its
entering information. C: its actual encounter has a conditional Markov
kernel on the complete record, preserving all recipient paths, physical
pushes, native clocks, pointwise receipts, and scored delivery marks.
Every integrable record utility has its actual conditional expectation
under this same kernel; neither a Markov value-bank reduction nor a
strategic inequality is inferred. -/
@[clause "21.11" 4]
theorem result_21_11_4_L645 (code : E.observed.InputCoding)
    {enter : Ω → X} {entry : Ω → ℝ≥0} {exit : Ω → WithTop ℝ≥0} {marks : Ω → Mark}
    (he : Measurable enter) (ha : Measurable entry) (hb : Measurable exit)
    (hm : Measurable marks) (entryBefore deadlineClosed : Bool) :
    IsMarkovKernel (E.observed.offerKernel code enter entry exit marks entryBefore deadlineClosed) ∧
    (μ.map enter) ⊗ₘ E.observed.offerKernel code enter entry exit marks entryBefore deadlineClosed=
      μ.map (fun ω ↦ (enter ω,
        E.observed.offerRecord entry exit marks entryBefore deadlineClosed ω)) ∧
    ∀ f : OfferRecord A N n V Λ Mark → ℝ,StronglyMeasurable f →
      Integrable (fun ω ↦ f
        (E.observed.offerRecord entry exit marks entryBefore deadlineClosed ω)) μ →
      μ[fun ω ↦ f (E.observed.offerRecord entry exit marks entryBefore deadlineClosed ω) |
        MeasurableSpace.comap enter inferInstance]=ᵐ[μ]
        fun ω ↦ ∫ z,f z ∂E.observed.offerKernel code enter entry exit marks
          entryBefore deadlineClosed (enter ω) := by
  exact ⟨E.observed.offerKernel_probability code enter entry exit marks entryBefore deadlineClosed,
    E.observed.offerKernel_jointlaw code he ha hb hm entryBefore deadlineClosed,
    fun f hf hi ↦ E.observed.offerKernel_conditional_read code he ha hb hm
      entryBefore deadlineClosed f hf hi⟩
end Kernel
end
end MindFormal.A641Awareness
