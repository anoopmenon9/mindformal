import MindFormal.Run.A595Trade.Finite
import MindFormal.Tools.A595Trade.FirstErrors
set_option linter.style.header false

namespace MindFormal.A595Trade
noncomputable section
open MeasureTheory Set
open scoped NNReal BigOperators
variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {N : ℕ}
  {M n : Fin N → ℕ} {V Λ : Fin N → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}

structure DecisionSlot (M : Fin N → ℕ) where
  horizon : ℝ≥0
  agent : Fin N
  index : ℕ
  label : Fin (M agent)
  entry : ℝ
  deadline : ℝ

namespace DecisionSlot
def seller (H : ℝ≥0) (o : Ticket M) : DecisionSlot M :=
  ⟨H, o.seller, o.sellerIndex, o.sellerLabel, o.assentEntry, o.deadline⟩
def buyer (H : ℝ≥0) (o : Ticket M) : DecisionSlot M :=
  ⟨H, o.buyer, o.buyerIndex, o.buyerLabel, o.assentEntry, o.deadline⟩
def Certified (r : GroupsWorld.ObservedContinuation μ ℱ (Fin N) M n V Λ J)
    (d : DecisionSlot M) (ω : Ω) : Prop :=
  FirstMargin r d.horizon ω d.agent d.index d.label d.entry d.deadline
end DecisionSlot

namespace Protocol
variable {r : GroupsWorld.ObservedContinuation μ ℱ (Fin N) M n V Λ J} (P : Protocol r)

/-- Enumeration and affordability, before native assent is certified.
The public book enumerates offers and never reads the reference ranks. -/
def OfferedPairs (m : ℕ) (ω : Ω) : Prop :=
  ∀ s b : Fin N, s.val ∈ P.holdings m ω → b.val ∉ P.holdings m ω → s < b →
    ∃ o ∈ P.book m ω, o.seller = s ∧ o.buyer = b ∧ o.represented = true ∧
      0 ≤ o.price ∧ o.price ≤ (P.state m ω).cash b

theorem finite_first_error_endpoint {K T D O : ℕ} (hK : K ≤ N)
    (hD : D ≤ 2 * O) (hT : K * (N - K) ≤ T)
    (hc : ∀ ω, (P.initial ω).holders.card = K)
    (decision : Fin D → Ω → DecisionSlot M)
    (sell buy : ℕ → Ω → Ticket M → Fin D)
    (hsell : ∀ m < T, ∀ ω o, o ∈ P.book m ω →
      decision (sell m ω o) ω = .seller (P.cut (m + 1) ω) o)
    (hbuy : ∀ m < T, ∀ ω o, o ∈ P.book m ω →
      decision (buy m ω o) ω = .buyer (P.cut (m + 1) ω) o)
    (hquote : ∀ m < T, ∀ ω o, o ∈ P.book m ω → o.nativeQuote = false)
    (survival : Set Ω) {εsurv : ℝ} (hsurv : μ.real survival ≤ εsurv)
    (horder : ∀ ω, ω ∉ survival → ∀ m < T, ∀ o ∈ P.book m ω, ∀ z,
      o.Legal (P.histories m ω) z → o.seller.val < o.buyer.val)
    (hoffers : ∀ ω, ω ∉ survival → ∀ m < T, P.OfferedPairs m ω)
    (entering : Fin D → Set Ω) (past : Fin D → MeasurableSpace Ω)
    (hsub : ∀ j, past j ≤ mΩ) (hp : ∀ j, MeasurableSet[past j] (entering j))
    (he : ∀ j, MeasurableSet {ω | ¬ (decision j ω).Certified r ω})
    (ε : Fin D → ℝ) (hε : ∀ j, 0 ≤ ε j)
    (hl : ∀ j, ∀ᵐ ω ∂μ, ω ∈ entering j →
      μ[({ω | ¬ (decision j ω).Certified r ω}).indicator (1 : Ω → ℝ) | past j] ω ≤ ε j)
    (hentering : ∀ ω, ω ∉ survival → ∀ j,
      (∀ k, k < j → (decision k ω).Certified r ω) → ω ∈ entering j) :
    D ≤ 2 * O ∧ μ.real {ω | P.holdings T ω ≠ top N K} ≤ εsurv + ∑ j, ε j := by
  classical
  let error := fun j ↦ {ω | ¬ (decision j ω).Certified r ω}
  have hb := first_error_bound error entering past hsub hp he ε hε hl survival hsurv
    (fun ω hn j hj ↦ hentering ω hn j (fun k hk ↦ not_not.mp (hj k hk)))
  refine ⟨hD, (measureReal_mono ?_).trans hb⟩
  intro ω hn
  by_cases hf : ω ∈ survival
  · exact Or.inl hf
  · by_contra herr
    have hgood : ∀ j, (decision j ω).Certified r ω := by
      intro j
      by_contra hh
      exact herr (Or.inr (mem_iUnion.mpr ⟨j, hh⟩))
    have hmarg (m : ℕ) (hm : m < T) (o : Ticket M) (ho : o ∈ P.book m ω) :
        TicketMargins r (P.cut (m + 1) ω) ω o := by
      have hs := hgood (sell m ω o)
      have hb := hgood (buy m ω o)
      rw [hsell m hm ω o ho] at hs
      rw [hbuy m hm ω o ho] at hb
      refine ⟨?_, ?_, hs, hb⟩ <;> simp [hquote m hm ω o ho]
    have hcover : ∀ m < T, P.PairCoverage m ω := by
      intro m hm s b hs hb hsb
      obtain ⟨o,ho,hos,hob,hr,hp,hf⟩ := hoffers ω hf m hm s b hs hb hsb
      exact ⟨o,ho,hos,hob,hr,hp,hf,hmarg m hm o ho⟩
    exact hn (P.finite_sweeps hK ω (hc ω) (horder ω hf) hcover
      ((deficit_bound hK (hc ω)).trans hT))

end Protocol
end
end MindFormal.A595Trade
