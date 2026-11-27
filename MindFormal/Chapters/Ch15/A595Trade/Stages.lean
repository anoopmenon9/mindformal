import MindTag
import MindFormal.Run.A595Trade.Stages
set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A595Trade
noncomputable section
open MeasureTheory Set
open scoped NNReal ENNReal BigOperators
variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {N : ℕ}
  {M n : Fin N → ℕ} {V Λ : Fin N → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {r : GroupsWorld.ObservedContinuation μ ℱ (Fin N) M n V Λ J}

/-- 18.33.1, L596. P: arbitrary original-source complete native histories, a legal ledger, represented meeting/role/price tickets and their actual first quote and bilateral assent races. H: meeting lower factors ρ, quote factors Q conditional on the actual meeting, and assent-or-failure factors γ conditional on the selected post-quote context; the joint meeting-and-first-quote branches are disjoint, and every implemented ticket is funded and improving outside the single failure event. Multiple prices in one meeting are permitted. C: their sum ΣρQγ is bounded by the full-past conditional probability of actual allocation progress or certificate failure, so any chosen p below this sum is a valid sparse opportunity bound. All rivals, actual releases, earlier events and complete returned-input continuations remain. -/
@[clause "18.33" 1]
theorem result_18_33_1_L596 {ι : Type*} [Fintype ι] {P : Protocol r} {m : ℕ}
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
