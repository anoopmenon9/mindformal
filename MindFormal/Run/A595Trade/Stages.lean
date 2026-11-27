import MindFormal.Run.A595Trade.Protocol
import MindFormal.Tools.A595Trade.ConditionalStages
set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A595Trade
noncomputable section
open MeasureTheory Set
open scoped NNReal BigOperators
variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {N : ℕ}
  {M n : Fin N → ℕ} {V Λ : Fin N → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {r : GroupsWorld.ObservedContinuation μ ℱ (Fin N) M n V Λ J}

def QuoteMargin (P : Protocol r) (m : ℕ) (o : Ω → Ticket M) : Set Ω :=
  {ω | FirstMargin r (Protocol.cut (mΩ := mΩ) (r := r) P (m+1) ω) ω (o ω).quoter (o ω).quoteIndex (o ω).quoteLabel
    (o ω).entry (o ω).quoteDeadline}

def AssentMargins (P : Protocol r) (m : ℕ) (o : Ω → Ticket M) (failed : Set Ω) : Set Ω :=
  failed ∪ {ω | FirstMargin r (Protocol.cut (mΩ := mΩ) (r := r) P (m+1) ω) ω (o ω).seller (o ω).sellerIndex
    (o ω).sellerLabel (o ω).assentEntry (o ω).deadline ∧
      FirstMargin r (Protocol.cut (mΩ := mΩ) (r := r) P (m+1) ω) ω (o ω).buyer (o ω).buyerIndex
        (o ω).buyerLabel (o ω).assentEntry (o ω).deadline}

/-- Source hypotheses on actual disjoint meeting/role/quote branches.
Different quoted prices within the same meeting are permitted; only their
joint meeting-and-first-quote events must be disjoint. -/
structure NativeStages {ι : Type*} [Fintype ι] (P : Protocol r) (m : ℕ)
    (past : MeasurableSpace Ω) where
  meeting : ι → Set Ω
  ticket : ι → Ω → Ticket M
  failed : Set Ω
  rho : ι → ℝ
  Q : ι → ℝ
  gamma : ι → ℝ
  mq : ι → MeasurableSpace Ω
  ma : ι → MeasurableSpace Ω
  past_quote : ∀ i, past ≤ mq i
  past_assent : ∀ i, past ≤ ma i
  quote_sub : ∀ i, mq i ≤ mΩ
  assent_sub : ∀ i, ma i ≤ mΩ
  meeting_measurable : ∀ i, MeasurableSet[mq i] (meeting i)
  quote_measurable : ∀ i, MeasurableSet[mΩ] (QuoteMargin (mΩ := mΩ) (r := r) P m (ticket i))
  assent_measurable : ∀ i, MeasurableSet[mΩ] (AssentMargins (mΩ := mΩ) (r := r) P m (ticket i) failed)
  post_quote : ∀ i, MeasurableSet[ma i] (meeting i ∩ QuoteMargin (mΩ := mΩ) (r := r) P m (ticket i))
  disjoint_trials : Pairwise (fun i j ↦ Disjoint (meeting i ∩ QuoteMargin (mΩ := mΩ) (r := r) P m (ticket i))
    (meeting j ∩ QuoteMargin (mΩ := mΩ) (r := r) P m (ticket j)))
  meeting_lower : ∀ i, ∀ᵐ ω ∂μ, rho i ≤ μ[(meeting i).indicator (1 : Ω → ℝ) | past] ω
  quote_nonneg : ∀ i, 0 ≤ Q i
  assent_nonneg : ∀ i, 0 ≤ gamma i
  quote_lower : ∀ i, ∀ᵐ ω ∂μ, ω ∈ meeting i → Q i ≤
    μ[(QuoteMargin (mΩ := mΩ) (r := r) P m (ticket i)).indicator (1 : Ω → ℝ) | mq i] ω
  assent_lower : ∀ i, ∀ᵐ ω ∂μ, ω ∈ meeting i ∩ QuoteMargin (mΩ := mΩ) (r := r) P m (ticket i) → gamma i ≤
    μ[(AssentMargins (mΩ := mΩ) (r := r) P m (ticket i) failed).indicator (1 : Ω → ℝ) | ma i] ω
  offered : ∀ i ω, ω ∈ meeting i → ω ∉ failed →
    ticket i ω ∈ Protocol.book (mΩ := mΩ) (r := r) P m ω ∧ (ticket i ω).represented = true ∧
    0 ≤ (ticket i ω).price ∧ (ticket i ω).seller.val ∈ Protocol.holdings (mΩ := mΩ) (r := r) P m ω ∧
    (ticket i ω).buyer.val ∉ Protocol.holdings (mΩ := mΩ) (r := r) P m ω ∧
    (ticket i ω).price ≤ (Protocol.state (mΩ := mΩ) (r := r) P m ω).cash (ticket i ω).buyer ∧
    (ticket i ω).quoteDeadline < (ticket i ω).assentEntry
  order : ∀ ω, ω ∉ failed → ∀ o ∈ Protocol.book (mΩ := mΩ) (r := r) P m ω, ∀ z,
    o.Legal (Protocol.histories (mΩ := mΩ) (r := r) P m ω) z → o.seller.val < o.buyer.val
  outcome_measurable : MeasurableSet[mΩ] (failed ∪ {ω | Protocol.holdings (mΩ := mΩ) (r := r) P (m+1) ω ≠ Protocol.holdings (mΩ := mΩ) (r := r) P m ω})

theorem NativeStages.lower {ι : Type*} [Fintype ι] {P : Protocol r} {m : ℕ}
    {past : MeasurableSpace Ω} (C : NativeStages (mΩ := mΩ) (r := r) (ι := ι) P m past) :
    ∀ᵐ ω ∂μ, (∑ i, (NativeStages.rho (mΩ := mΩ) C) i * (NativeStages.Q (mΩ := mΩ) C) i * (NativeStages.gamma (mΩ := mΩ) C) i) ≤
      μ[((NativeStages.failed (mΩ := mΩ) C) ∪ {ω | Protocol.holdings (mΩ := mΩ) (r := r) P (m+1) ω ≠ Protocol.holdings (mΩ := mΩ) (r := r) P m ω}).indicator (1 : Ω → ℝ) | past] ω := by
  let : MeasurableSpace Ω := mΩ
  apply stages_conditional_factor (mΩ := mΩ) past (NativeStages.meeting (mΩ := mΩ) C) (QuoteMargin (mΩ := mΩ) (r := r) P m ∘ (NativeStages.ticket (mΩ := mΩ) C))
    (fun i ↦ AssentMargins (mΩ := mΩ) (r := r) P m ((NativeStages.ticket (mΩ := mΩ) C) i) (NativeStages.failed (mΩ := mΩ) C)) (NativeStages.rho (mΩ := mΩ) C) (NativeStages.Q (mΩ := mΩ) C) (NativeStages.gamma (mΩ := mΩ) C) (NativeStages.mq (mΩ := mΩ) C) (NativeStages.ma (mΩ := mΩ) C)
    (NativeStages.past_quote (mΩ := mΩ) C) (NativeStages.past_assent (mΩ := mΩ) C) (NativeStages.quote_sub (mΩ := mΩ) C) (NativeStages.assent_sub (mΩ := mΩ) C) (NativeStages.meeting_measurable (mΩ := mΩ) C)
    (NativeStages.quote_measurable (mΩ := mΩ) C) (NativeStages.assent_measurable (mΩ := mΩ) C) (NativeStages.post_quote (mΩ := mΩ) C) (NativeStages.disjoint_trials (mΩ := mΩ) C) (NativeStages.meeting_lower (mΩ := mΩ) C)
    (NativeStages.quote_nonneg (mΩ := mΩ) C) (NativeStages.assent_nonneg (mΩ := mΩ) C) (NativeStages.quote_lower (mΩ := mΩ) C) (NativeStages.assent_lower (mΩ := mΩ) C) (NativeStages.outcome_measurable (mΩ := mΩ) C)
  intro i ω hω
  rcases hω with ⟨⟨hm,hq⟩,ha⟩
  by_cases hf : ω ∈ (NativeStages.failed (mΩ := mΩ) C)
  · exact Or.inl hf
  · right
    have ht := (NativeStages.offered (mΩ := mΩ) C) i ω hm hf
    have hass : _ ∧ _ := ha.resolve_left hf
    have hmarks : TicketMargins (mΩ := mΩ) r (Protocol.cut (mΩ := mΩ) (r := r) P (m+1) ω) ω ((NativeStages.ticket (mΩ := mΩ) C) i ω) :=
      ⟨fun _ ↦ hq, fun _ ↦ ht.2.2.2.2.2.2, hass.1, hass.2⟩
    apply Ticket.sweep_progress _ _ _ ((NativeStages.order (mΩ := mΩ) C) ω hf)
    exact ⟨(NativeStages.ticket (mΩ := mΩ) C) i ω, ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1,
      ht.2.2.2.2.1, ht.2.2.2.2.2.1, TicketMargins.marks (mΩ := mΩ) hmarks⟩

end
end MindFormal.A595Trade
