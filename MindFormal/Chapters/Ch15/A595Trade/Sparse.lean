import MindTag
import MindFormal.Run.A595Trade.Sparse
import MindFormal.Tools.A595Trade.Paths
import MindFormal.Run.A595Trade.Contracts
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
  (P : Protocol r)

/-- 18.32.1, L596. P: the same complete native legal protocol with arbitrary original source type and no complete-sweep requirement. H: every actual transfer on a still-certified finite prefix strictly raises the fixed ranking, cumulative failure is monotone, and predictable conditional progress-or-failure chances in [0,1] have divergent cumulative hazard on any infinite unfinished certified path. All bounds condition on the complete available past. C: almost surely on whole-run certification the literal allocation reaches the top K. Artificial successes after completion/failure are bookkeeping only; no independence or infinite-time claim from a finite failure certificate is used. -/
@[clause "18.32" 1]
theorem result_18_32_1_L596 {K L : ℕ} (hK : K ≤ N)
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

omit [IsProbabilityMeasure μ] in
/-- 18.32.2, L596. P/H: conserved K≤N unit-capacity native legal transfers implementing a fixed strict ranking for the whole asserted route. C: actual gross improving transfers are bounded by the initial rank deficit L0≤K(N−K), L0 successful blocks force completion, and top holdings cannot depart. L0=0, K=0 and K=N are included. Individual rank jumps can exceed one and only improve the bound. -/
@[clause "18.32" 2]
theorem result_18_32_2_L596 {K : ℕ} (hK : K ≤ N) (ω : Ω)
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

/-- 18.32.3, L596. P: the actual native protocol, cumulative certificate failures and a full-past filtration. H: protected actual transfers through the chosen finite endpoint, deterministic lower chances p_m valid conditional on every still-certified unfinished past, and endpoint failure mass ε. C: actual unfinished probability is at most min(1, ε plus the sum of coefficients below L0 in the product of (1−p_m)+p_m z), TR2.2. The adapted Bernoulli domination is derived without independence; artificial ones are used after target/failure, and common failure is paid once. The constant-chance specialization is the binomial tail with impossible j>m terms zero, proved in Binomial. -/
@[clause "18.32" 3]
theorem result_18_32_3_L596 {K L : ℕ} (hK : K ≤ N)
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

/-- 18.32.4, L596. P: actual whole-run native legal settlement and its complete-past conditional probabilities. H: K conserved, every actual transfer preserves the strict order for the entire run, initial deficit L0, and a constant conditional chance p>0 whenever unfinished; no independent encounters are assumed. C: expected extended number of unfinished blocks is at most L0/p, including L0=0. The same statement includes the fully quantified predictable divergent-hazard completion arm without a common positive bound under its whole-run certificate. Finite survival protection alone supplies only result_18_32_3_L596. -/
@[clause "18.32" 4]
theorem result_18_32_4_L596 : ConstantWaitingLaw ∧ PredictableCompletionLaw :=
  ⟨@ConstantWaitingLaw_proved, @PredictableCompletionLaw_proved⟩

omit [IsProbabilityMeasure μ] in
/-- 18.32.5, L596. P: a fixed executable graph on finite valid allocations and the actual native holdings process. H: every supported edge is an actual strictly improving unit transfer, actual supported steps, outgoing recurrence conditional on arrival, and positive probability of every stated finite executable support path, with strictly increasing actual visit times. Funding, quotes and assent must be certified uniformly on all reachable ledgers; changing cash context requires an enlarged state. C: the actual holdings reach and stay at the target almost surely if and only if it is the sole reachable sink. The finite rank decrease derives termination; no terminal distribution or conclusion is supplied as a hypothesis. -/
@[clause "18.32" 5]
theorem result_18_32_5_L596 {K : ℕ} (hK : K ≤ N) (initial : Finset ℕ)
    (edge : Finset ℕ → Finset ℕ → Prop)
    (he : ∀ a b, edge a b → a.card = K ∧ a ⊆ Finset.range N ∧ Improving N a b)
    (hstart : ∀ ω, P.holdings 0 ω = initial)
    (hlaw : ∀ᵐ ω ∂μ, Supported edge (fun m ↦ P.holdings m ω))
    (hrec : ∀ᵐ ω ∂μ, Recurrent edge (fun m ↦ P.holdings m ω))
    (hpositive : ∀ y, ∀ path : SupportPath edge initial y,
      0 < μ {ω | ∃ m, path.Seen (fun j ↦ P.holdings j ω) m}) :
    (∀ᵐ ω ∂μ, ∃ m, ∀ j, m ≤ j → P.holdings j ω = top N K) ↔
      ∀ y, Relation.ReflTransGen edge initial y → Sink edge y → y = top N K := by
  apply reachable_sink_iff edge (deficit N K) _ initial (top N K) P.holdings
    hstart hlaw hrec (positive_path_endpoint P.holdings hpositive)
  intro a b hab
  obtain ⟨hc,hr,s,hs,t,htN,ht,hst,heq⟩ := he a b hab
  have hd := improving_transfer_deficit hK hc hr hs ht htN hst
  rw [heq]
  omega

end
end MindFormal.A595Trade
