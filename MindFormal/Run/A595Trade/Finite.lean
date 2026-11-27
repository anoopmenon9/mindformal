import MindFormal.Run.A595Trade.Protocol
import MindFormal.Tools.A595Trade.FiniteSweeps
set_option linter.style.header false

namespace MindFormal.A595Trade
noncomputable section
open MeasureTheory Set
open scoped NNReal
variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {N : ℕ}
  {M n : Fin N → ℕ} {V Λ : Fin N → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
namespace Protocol
variable {r : GroupsWorld.ObservedContinuation μ ℱ (Fin N) M n V Λ J} (P : Protocol r)

theorem rank_prefix {K T : ℕ} (hK : K ≤ N) (ω : Ω)
    (hc : (P.initial ω).holders.card = K)
    (horder : ∀ m < T, ∀ o ∈ P.book m ω, ∀ z,
      o.Legal (P.histories m ω) z → o.seller.val < o.buyer.val) :
    RankPrefix N K (fun m ↦ P.holdings m ω) T := by
  refine ⟨fun m _ ↦ ⟨((P.conservation m ω).1).trans hc, (P.state m ω).within⟩, ?_⟩
  intro m hm
  exact Ticket.run_rank_step _ _ _ hK (((P.conservation m ω).1).trans hc) (horder m hm)

theorem finite_sweeps {K T : ℕ} (hK : K ≤ N) (ω : Ω)
    (hc : (P.initial ω).holders.card = K)
    (horder : ∀ m < T, ∀ o ∈ P.book m ω, ∀ z,
      o.Legal (P.histories m ω) z → o.seller.val < o.buyer.val)
    (hcover : ∀ m < T, P.PairCoverage m ω)
    (hT : deficit N K (P.holdings 0 ω) ≤ T) :
    P.holdings T ω = top N K := by
  apply rankPrefix_sweeps hK (P.rank_prefix hK ω hc horder) _ hT
  intro m hm hn
  exact P.pair_coverage_progress hK (((P.conservation m ω).1).trans hc) hn
    (hcover m hm) (horder m hm)

theorem finite_uniform_sweeps {K : ℕ} (hK : K ≤ N) (ω : Ω)
    (hc : (P.initial ω).holders.card = K)
    (horder : ∀ m < K * (N - K), ∀ o ∈ P.book m ω, ∀ z,
      o.Legal (P.histories m ω) z → o.seller.val < o.buyer.val)
    (hcover : ∀ m < K * (N - K), P.PairCoverage m ω) :
    P.holdings (K * (N - K)) ω = top N K := by
  exact P.finite_sweeps hK ω hc horder hcover
    (deficit_bound hK hc)

end Protocol
end
end MindFormal.A595Trade
