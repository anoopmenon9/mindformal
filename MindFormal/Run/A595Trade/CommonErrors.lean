import MindFormal.Run.A595Trade.FinitePrice
import MindFormal.Run.A595Trade.FirstErrors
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

namespace Protocol
variable {r : GroupsWorld.ObservedContinuation μ ℱ (Fin N) M n V Λ J} (P : Protocol r)

theorem common_first_error_endpoint {K T D O : ℕ} (hK : 0 < K) (hKN : K < N)
    (hD : D ≤ 2 * O) (hT : ∀ ω, missing (top N K) (P.initial ω).holders = T)
    (c b : ℕ → ℝ) (hcpos : ∀ i < N, 0 < c i) (hb : StrictMonoOn b (Iio N))
    (price : ℝ) (hprice : b (N - K - 1) < price ∧ price < b (N - K))
    (hpricebook : ∀ m < T, ∀ ω o, o ∈ P.book m ω → o.price = price)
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
      o.Legal (P.histories m ω) z →
      bundleUtility (c o.seller.val) (b o.seller.val) true (z.cash o.seller) <
        bundleUtility (c o.seller.val) (b o.seller.val) false (z.cash o.seller + o.price) ∧
      bundleUtility (c o.buyer.val) (b o.buyer.val) false (z.cash o.buyer) <
        bundleUtility (c o.buyer.val) (b o.buyer.val) true (z.cash o.buyer - o.price))
    (hoffers : ∀ ω, ω ∉ survival → ∀ m < T, P.OfferedPairs m ω)
    (entering : Fin D → Set Ω) (past : Fin D → MeasurableSpace Ω)
    (hsub : ∀ j, past j ≤ mΩ) (hp : ∀ j, MeasurableSet[past j] (entering j))
    (he : ∀ j, MeasurableSet {ω | ¬ (decision j ω).Certified r ω})
    (ε : Fin D → ℝ) (hε : ∀ j, 0 ≤ ε j)
    (hl : ∀ j, ∀ᵐ ω ∂μ, ω ∈ entering j →
      μ[({ω | ¬ (decision j ω).Certified r ω}).indicator (1 : Ω → ℝ) | past j] ω ≤ ε j)
    (hentering : ∀ ω, ω ∉ survival → ∀ j,
      (∀ k, k < j → (decision k ω).Certified r ω) → ω ∈ entering j) :
    D ≤ 2 * O ∧ μ.real {ω | ¬ (P.holdings T ω = top N K ∧ P.gross T ω = T ∧
      P.prices T ω = List.replicate T price ∧
      (∀ i, (P.state T ω).cash i - (P.initial ω).cash i =
        price * (unitHolding (P.initial ω).holders i.val - unitHolding (top N K) i.val)))} ≤
      εsurv + ∑ j, ε j := by
  classical
  let error := fun j ↦ {ω | ¬ (decision j ω).Certified r ω}
  have hbill := first_error_bound error entering past hsub hp he ε hε hl survival hsurv
    (fun ω hn j hj ↦ hentering ω hn j (fun k hk ↦ not_not.mp (hj k hk)))
  refine ⟨hD, (measureReal_mono ?_).trans hbill⟩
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
    apply hn
    have h := P.learned_price_sweeps hK hKN ω (hc ω) c b hcpos hb price hprice
      (fun m hm o ho ↦ hpricebook m (by rwa [hT ω] at hm) ω o ho)
      (fun m hm ↦ horder ω hf m (by rwa [hT ω] at hm))
      (fun m hm ↦ hcover m (by rwa [hT ω] at hm))
    simpa only [hT ω] using h

end Protocol
end
end MindFormal.A595Trade
