import MindFormal.Run.A595Trade.Finite
import MindFormal.Run.A595Trade.RankBounds
import MindFormal.Tools.A595Trade.HazardCompletion
import MindFormal.Tools.A595Trade.Binomial
import MindFormal.Tools.A595Trade.Graph
set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A595Trade
noncomputable section
open MeasureTheory Set
open scoped NNReal ENNReal
variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {N : ℕ}
  {M n : Fin N → ℕ} {V Λ : Fin N → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
namespace Protocol
variable {r : GroupsWorld.ObservedContinuation μ ℱ (Fin N) M n V Λ J} (P : Protocol r)

theorem sparse_completion {K L : ℕ} (hK : K ≤ N)
    (hc : ∀ ω, (P.initial ω).holders.card = K)
    (failed : ℕ → Set Ω) (hf : Monotone failed)
    (ho : ∀ m ω, ω ∉ failed m → ∀ j < m, ∀ o ∈ P.book j ω, ∀ z,
      o.Legal (P.histories j ω) z → o.seller.val < o.buyer.val)
    (hL : ∀ ω, deficit N K (P.holdings 0 ω) = L)
    (past : ℕ → MeasurableSpace Ω) (hsub : ∀ j, past j ≤ mΩ)
    (hu : ∀ j, MeasurableSet[past j] {ω | P.holdings j ω ≠ top N K ∧ ω ∉ failed j})
    (hs : ∀ j, MeasurableSet[mΩ] (terminatedTrials N K P.holdings failed j))
    (p : ℕ → Ω → ℝ) (hp : ∀ j, Measurable[past j] (p j))
    (hp01 : ∀ j ω, 0 ≤ p j ω ∧ p j ω ≤ 1)
    (hl : ∀ j, ∀ᵐ ω ∂μ, P.holdings j ω ≠ top N K → ω ∉ failed j → p j ω ≤
      μ[(terminatedTrials N K P.holdings failed j).indicator (1 : Ω → ℝ) | past j] ω)
    (hdiv : ∀ ω, (∀ j, P.holdings j ω ≠ top N K ∧ ω ∉ failed j) →
      (∑' j, ENNReal.ofReal (p j ω)) = ⊤) :
    ∀ᵐ ω ∂μ, (∀ j, ω ∉ failed j) → ∃ j, P.holdings j ω = top N K := by
  exact divergent_hazard_completion P.holdings failed hf
    (fun m ω hn ↦ P.rank_prefix hK ω (hc ω) (ho m ω hn)) L hL past hsub hu hs p hp hp01 hl hdiv

theorem sparse_finite {K L : ℕ} (hK : K ≤ N)
    (hc : ∀ ω, (P.initial ω).holders.card = K)
    (failed : ℕ → Set Ω) (hf : Monotone failed)
    (past : ℕ → MeasurableSpace Ω) (hsub : ∀ j, past j ≤ mΩ)
    (hm : Monotone past) (hknown : ∀ j, MeasurableSet[past (j + 1)]
      (terminatedTrials N K P.holdings failed j))
    (hstop : ∀ j, MeasurableSet[past j] {ω | P.holdings j ω = top N K ∨ ω ∈ failed j})
    (p : ℕ → ℝ) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    (hl : ∀ j, ∀ᵐ ω ∂μ, P.holdings j ω ≠ top N K → ω ∉ failed j → p j ≤
      μ[(terminatedTrials N K P.holdings failed j).indicator (1 : Ω → ℝ) | past j] ω)
    (m : ℕ) (ho : ∀ ω, ω ∉ failed m → ∀ j < m, ∀ o ∈ P.book j ω, ∀ z,
      o.Legal (P.histories j ω) z → o.seller.val < o.buyer.val)
    (hL : ∀ ω, deficit N K (P.holdings 0 ω) = L) {ε : ℝ}
    (hfail : μ.real (failed m) ≤ ε) :
    μ.real {ω | P.holdings m ω ≠ top N K} ≤ min 1 (bernoulliTail p m L + ε) := by
  exact finite_endpoint_bound hK P.holdings failed hf past hsub hm hknown hstop p hp hl m
    (fun ω hn ↦ P.rank_prefix hK ω (hc ω) (ho ω hn)) hL hfail

theorem sparse_expected {K L : ℕ} (hK : K ≤ N)
    (hc : ∀ᵐ ω ∂μ, (P.initial ω).holders.card = K)
    (ho : ∀ᵐ ω ∂μ, ∀ m o, o ∈ P.book m ω → ∀ z,
      o.Legal (P.histories m ω) z → o.seller.val < o.buyer.val)
    (hL : ∀ᵐ ω ∂μ, deficit N K (P.holdings 0 ω) = L)
    (past : ℕ → MeasurableSpace Ω) (hsub : ∀ j, past j ≤ mΩ)
    (hu : ∀ j, MeasurableSet[past j] {ω | P.holdings j ω ≠ top N K})
    (hm : ∀ j, MeasurableSet[mΩ] {ω | P.holdings (j + 1) ω ≠ P.holdings j ω})
    {p : ℝ} (hp : 0 < p)
    (hl : ∀ j, ∀ᵐ ω ∂μ, P.holdings j ω ≠ top N K → p ≤
      μ[({ω | P.holdings (j + 1) ω ≠ P.holdings j ω}).indicator (1 : Ω → ℝ) | past j] ω) :
    (∫⁻ ω, SparseAgreement.extendedWait (fun j ↦ {ω | P.holdings j ω ≠ top N K}) ω ∂μ) ≤
      ENNReal.ofReal ((L:ℝ)/p) := by
  apply expected_completion_blocks P.holdings _ hL past hsub hu hm hp hl
  filter_upwards [hc,ho] with ω hc ho
  exact P.rank_route hK ω hc ho

omit [IsProbabilityMeasure μ] in
theorem sparse_rank_budget {K : ℕ} (hK : K ≤ N) (ω : Ω)
    (hc : (P.initial ω).holders.card = K)
    (ho : ∀ m o, o ∈ P.book m ω → ∀ z,
      o.Legal (P.histories m ω) z → o.seller.val < o.buyer.val) :
    (∀ m, P.gross m ω ≤ deficit N K (P.holdings 0 ω)) ∧
      deficit N K (P.holdings 0 ω) ≤ K * (N - K) ∧
      (∀ m, deficit N K (P.holdings 0 ω) ≤ progressCount (fun j ↦ P.holdings j ω) m →
        P.holdings m ω = top N K) ∧
      (∀ m, P.holdings m ω = top N K → P.holdings (m + 1) ω = top N K) := by
  have hr := P.rank_route hK ω hc ho
  exact ⟨fun m ↦ (P.gross_rank_bound hK ω hc (fun j _ ↦ ho j)).1,
    deficit_bound hK hc, fun m hm ↦ rankRoute_completion hK hr m hm,
    fun _ hm ↦ rankRoute_no_departure hr hm⟩

omit [IsProbabilityMeasure μ] in
theorem sparse_sink_test {K : ℕ} (hK : K ≤ N) (initial : Finset ℕ)
    (edge : Finset ℕ → Finset ℕ → Prop)
    (he : ∀ a b, edge a b → a.card = K ∧ a ⊆ Finset.range N ∧ Improving N a b)
    (hstart : ∀ ω, P.holdings 0 ω = initial)
    (hlaw : ∀ᵐ ω ∂μ, Supported edge (fun m ↦ P.holdings m ω))
    (hrec : ∀ᵐ ω ∂μ, Recurrent edge (fun m ↦ P.holdings m ω))
    (hpositive : ∀ y, Relation.ReflTransGen edge initial y →
      0 < μ {ω | ∃ m, P.holdings m ω = y}) :
    (∀ᵐ ω ∂μ, ∃ m, ∀ j, m ≤ j → P.holdings j ω = top N K) ↔
      ∀ y, Relation.ReflTransGen edge initial y → Sink edge y → y = top N K := by
  apply reachable_sink_iff edge (deficit N K) _ initial (top N K) P.holdings
    hstart hlaw hrec hpositive
  intro a b hab
  obtain ⟨hc,hr,s,hs,t,htN,ht,hst,heq⟩ := he a b hab
  have hd := improving_transfer_deficit hK hc hr hs ht htN hst
  rw [heq]
  omega
end Protocol
end
end MindFormal.A595Trade
