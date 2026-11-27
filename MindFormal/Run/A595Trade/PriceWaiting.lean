import MindFormal.Run.A595Trade.FinitePrice
import MindFormal.Run.A595Trade.Sparse
set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A595Trade
noncomputable section
open MeasureTheory Set
open scoped NNReal ENNReal
attribute [local instance] Classical.propDecidable
variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {N : ℕ}
  {M n : Fin N → ℕ} {V Λ : Fin N → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {r : GroupsWorld.ObservedContinuation μ ℱ (Fin N) M n V Λ J}
namespace Protocol
variable (P : Protocol r)

def missingCost (K : ℕ) (m : ℕ) (ω : Ω) : ℕ := missing (top N K) (P.holdings m ω)

omit [IsProbabilityMeasure μ] in
theorem missingCost_zero {K : ℕ} (hK : K ≤ N) (ω : Ω)
    (hc : (P.initial ω).holders.card = K) (m : ℕ) :
    P.missingCost K m ω = 0 ↔ P.holdings m ω = top N K :=
  missing_zero_iff ((P.conservation m ω).1.trans (hc.trans (top_card hK).symm))

omit [IsProbabilityMeasure μ] in
theorem missingCost_step {K : ℕ} (m : ℕ) (ω : Ω)
    (hd : ∀ o ∈ P.book m ω, ∀ z, o.Legal (P.histories m ω) z →
      o.seller.val ∉ top N K ∧ o.buyer.val ∈ top N K) :
    P.missingCost K (m + 1) ω ≤ P.missingCost K m ω ∧
      (P.missingCost K (m + 1) ω < P.missingCost K m ω ↔
        P.holdings (m + 1) ω ≠ P.holdings m ω) := by
  have ha := Ticket.direct_accounting (P.book m ω) (P.histories m ω) (P.state m ω)
    (top N K) hd
  change _ + P.missingCost K (m + 1) ω = P.missingCost K m ω at ha
  refine ⟨by omega, ?_⟩
  constructor
  · intro hlt he
    have hh : P.missingCost K (m + 1) ω = P.missingCost K m ω := congrArg (missing (top N K)) he
    omega
  · intro hne
    have hn : Ticket.executionCount (P.book m ω) (P.histories m ω) (P.state m ω) ≠ 0 := by
      intro hz
      exact hne (congrArg Ledger.holders (Ticket.no_execution _ _ _ hz))
    omega

omit [IsProbabilityMeasure μ] in
theorem price_trials {K : ℕ} (hK : K ≤ N)
    (hc : ∀ ω, (P.initial ω).holders.card = K) (failed : ℕ → Set Ω)
    (hd : ∀ j ω, ω ∉ failed (j + 1) → ∀ o ∈ P.book j ω, ∀ z,
      o.Legal (P.histories j ω) z → o.seller.val ∉ top N K ∧ o.buyer.val ∈ top N K) (j : ℕ) :
    costTrials (P.missingCost K) failed j = terminatedTrials N K P.holdings failed j := by
  ext ω
  by_cases hf : ω ∈ failed (j + 1)
  · simp [costTrials, terminatedTrials, hf]
  · simp only [costTrials, terminatedTrials, mem_ofPred_eq, hf,
      P.missingCost_zero hK ω (hc ω) j, (P.missingCost_step j ω (hd j ω hf)).2]

theorem price_finite {K Q : ℕ} (hK : K ≤ N)
    (hc : ∀ ω, (P.initial ω).holders.card = K)
    (failed : ℕ → Set Ω) (hf : Monotone failed)
    (hd : ∀ j ω, ω ∉ failed (j + 1) → ∀ o ∈ P.book j ω, ∀ z,
      o.Legal (P.histories j ω) z → o.seller.val ∉ top N K ∧ o.buyer.val ∈ top N K)
    (hQ : ∀ ω, P.missingCost K 0 ω = Q)
    (past : ℕ → MeasurableSpace Ω) (hsub : ∀ j, past j ≤ mΩ) (hm : Monotone past)
    (hknown : ∀ j, MeasurableSet[past (j + 1)] (terminatedTrials N K P.holdings failed j))
    (hstop : ∀ j, MeasurableSet[past j] {ω | P.holdings j ω = top N K ∨ ω ∈ failed j})
    (p : ℕ → ℝ) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    (hl : ∀ j, ∀ᵐ ω ∂μ, P.holdings j ω ≠ top N K → ω ∉ failed j → p j ≤
      μ[(terminatedTrials N K P.holdings failed j).indicator (1 : Ω → ℝ) | past j] ω)
    (m : ℕ) {ε : ℝ} (hfail : μ.real (failed m) ≤ ε) :
    μ.real {ω | P.holdings m ω ≠ top N K} ≤ min 1 (bernoulliTail p m Q + ε) := by
  have he (j : ℕ) : {ω | P.missingCost K j ω = 0} = {ω | P.holdings j ω = top N K} := by
    ext ω; exact P.missingCost_zero hK ω (hc ω) j
  have hstop' (j : ℕ) : MeasurableSet[past j] {ω | P.missingCost K j ω = 0 ∨ ω ∈ failed j} := by
    simpa only [show {ω | P.missingCost K j ω = 0 ∨ ω ∈ failed j} =
      {ω | P.holdings j ω = top N K ∨ ω ∈ failed j} from by
        ext ω; simp only [mem_ofPred_eq, P.missingCost_zero hK ω (hc ω) j]] using hstop j
  have hb := finite_cost_endpoint (P.missingCost K) failed hf past hsub hm
    (fun j ↦ by rw [P.price_trials hK hc failed hd]; exact hknown j) hstop' p hp
    (fun j ↦ by
      rw [P.price_trials hK hc failed hd]
      filter_upwards [hl j] with ω hω hn hfω
      exact hω (fun ht ↦ hn ((P.missingCost_zero hK ω (hc ω) j).mpr ht)) hfω)
    m (fun ω hn j hj ↦ (P.missingCost_step j ω (hd j ω
      (fun hh ↦ hn (hf (by omega) hh)))).1) hQ hfail
  simpa only [show {ω | P.missingCost K m ω ≠ 0} = {ω | P.holdings m ω ≠ top N K} from by
    ext ω; simp only [mem_ofPred_eq, ne_eq, P.missingCost_zero hK ω (hc ω) m]] using hb

theorem price_expected {K Q : ℕ} (hK : K ≤ N)
    (hc : ∀ ω, (P.initial ω).holders.card = K)
    (hd : ∀ j ω o, o ∈ P.book j ω → ∀ z, o.Legal (P.histories j ω) z →
      o.seller.val ∉ top N K ∧ o.buyer.val ∈ top N K)
    (hQ : ∀ᵐ ω ∂μ, P.missingCost K 0 ω = Q)
    (past : ℕ → MeasurableSpace Ω) (hsub : ∀ j, past j ≤ mΩ)
    (hu : ∀ j, MeasurableSet[past j] {ω | P.holdings j ω ≠ top N K})
    (hm : ∀ j, MeasurableSet[mΩ] {ω | P.holdings (j + 1) ω ≠ P.holdings j ω})
    {p : ℝ} (hp : 0 < p)
    (hl : ∀ j, ∀ᵐ ω ∂μ, P.holdings j ω ≠ top N K → p ≤
      μ[({ω | P.holdings (j + 1) ω ≠ P.holdings j ω}).indicator (1 : Ω → ℝ) | past j] ω) :
    (∫⁻ ω, SparseAgreement.extendedWait (fun j ↦ {ω | P.holdings j ω ≠ top N K}) ω ∂μ) ≤
      ENNReal.ofReal ((Q : ℝ) / p) := by
  have he (j : ℕ) : {ω | P.missingCost K j ω ≠ 0} = {ω | P.holdings j ω ≠ top N K} := by
    ext ω; simp only [mem_ofPred_eq, ne_eq, P.missingCost_zero hK ω (hc ω) j]
  have hd' (j : ℕ) : {ω | P.missingCost K (j + 1) ω < P.missingCost K j ω} =
      {ω | P.holdings (j + 1) ω ≠ P.holdings j ω} := by
    ext ω; exact (P.missingCost_step j ω (hd j ω)).2
  have hb := expected_cost_wait (P.missingCost K)
    (.of_forall fun ω j ↦ (P.missingCost_step j ω (hd j ω)).1) hQ past hsub
    (fun j ↦ by rw [he j]; exact hu j) (fun j ↦ by rw [hd' j]; exact hm j) hp
    (fun j ↦ by
      rw [hd' j]
      filter_upwards [hl j] with ω hω
      intro hn
      exact hω (fun ht ↦ hn ((P.missingCost_zero hK ω (hc ω) j).mpr ht)))
  simpa only [he] using hb

end Protocol
end
end MindFormal.A595Trade
