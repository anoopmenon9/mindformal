import MindTag
import MindFormal.Run.A595Trade.RankBounds
set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A595Trade
noncomputable section
open MeasureTheory Set
open scoped NNReal ENNReal BigOperators
variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {N : ℕ}
  {M n : Fin N → ℕ} {V Λ : Fin N → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {r : GroupsWorld.ObservedContinuation μ ℱ (Fin N) M n V Λ J}
  (P : Protocol r)

/-- 18.12.1, L596. P: an arbitrary original-source finite heterogeneous complete native continuation and a legal public offer/settlement protocol. H: K≤N conserved units, each actual legal transfer strictly raises the preserved reference ranking, and every lower-owner/higher-nonowner pair has a represented nonnegative affordable ticket with actual first quote and both assent margins through the finite K(N−K) sweeps. These margins include every output rival, the actual refractory release, pulse expiry and earlier eligible events. C: literal settled holdings at that finite endpoint are exactly the top K. The given continuation retains complete I–III/D4, both relation writers, vector values, gain, traces, both clocks, native pulses and returned input; no eternal protection is asserted. -/
@[clause "18.12" 1]
theorem result_18_12_1_L596 {K : ℕ} (hK : K ≤ N) (ω : Ω)
    (hc : (P.initial ω).holders.card = K)
    (horder : ∀ m < K * (N - K), ∀ o ∈ P.book m ω, ∀ z,
      o.Legal (P.histories m ω) z → o.seller.val < o.buyer.val)
    (hcover : ∀ m < K * (N - K), P.PairCoverage m ω) :
    P.holdings (K * (N - K)) ω = top N K := by
  exact P.finite_sweeps hK ω hc horder hcover
    (deficit_bound hK hc)

/-- 18.12.2, L596. P/H: the same finite certified native pair-and-price sweep protocol with strict reference comparisons and conserved K≤N unit-capacity holdings. C: at most K(N−K) sweeps and at most K(N−K) individually executed improving trades suffice. The gross count includes every execution in a multi-trade block. K=0 and K=N include the empty route. All histories have arbitrary original source type. -/
@[clause "18.12" 2]
theorem result_18_12_2_L596 {K : ℕ} (hK : K ≤ N) (ω : Ω)
    (hc : (P.initial ω).holders.card = K)
    (ho : ∀ m < K * (N - K), ∀ o ∈ P.book m ω, ∀ z,
      o.Legal (P.histories m ω) z → o.seller.val < o.buyer.val)
    (hcover : ∀ m < K * (N - K), P.PairCoverage m ω) :
    P.holdings (K * (N - K)) ω = top N K ∧
      P.gross (K * (N - K)) ω ≤ K * (N - K) :=
  ⟨P.finite_uniform_sweeps hK ω hc ho hcover, (P.gross_rank_bound hK ω hc ho).1.trans
    (P.gross_rank_bound hK ω hc ho).2⟩

end
end MindFormal.A595Trade
