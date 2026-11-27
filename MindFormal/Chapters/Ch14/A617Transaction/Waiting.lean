import MindTag
import MindFormal.Chapters.Ch14.A617Transaction.Read
import MindFormal.Run.A595Trade.Sparse
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12

namespace MindFormal.A617Transaction
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A595Trade
open CountableScopeRepair.CompleteProjection CountableScopeRepair
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

/-- A positive adverse writer rate imposes an upper physical deadline.
A finite number of encounters imposes a lower deadline. Both are required;
there are always longer times that violate preservation. -/
theorem joint_deadline {d Δ b H encounter : ℝ} (hd : 0 < d) :
    (encounter ≤ H ∧ d*H+b < Δ) ↔
      encounter ≤ H ∧ H < (Δ-b)/d := by
  rw [lt_div_iff₀ hd]
  constructor <;> rintro ⟨he,hp⟩ <;> constructor
  · exact he
  · nlinarith
  · exact he
  · nlinarith

theorem extra_time_loses_budget {d Δ b : ℝ} (hd : 0 < d) (H : ℝ) :
    ∃ H' > H, ¬d*H'+b < Δ := by
  refine ⟨max H ((Δ-b)/d)+1,by linarith [le_max_left H ((Δ-b)/d)],?_⟩
  rw [not_lt]
  have hh := mul_le_mul_of_nonneg_left (le_max_right H ((Δ-b)/d)) hd.le
  rw [mul_div_cancel₀ _ hd.ne'] at hh
  nlinarith

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Countable J] {N : ℕ}
  {M n : Fin N → ℕ} {V Λ : Fin N → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := Fin N) (N := M) (n := n) (V := V) (Λ := Λ) hB)
  {H : ℝ≥0} (w : E.observed.EquationWindow hB H)

omit [Countable J] in
/-- TR4: a finite actual ledger endpoint is certified only on the joint
comparison-preservation and encounter deadline. TR4.2 supplies the failure
bill from the full native smooth reads; F4's conditional finite waiting
law supplies the encounter tail. Neither is an assumed owner endpoint. -/
@[clause "17.19" 4]
theorem result_17_19_4_L619 {KRead : Type*} [Fintype KRead]
    (member : KRead → Fin N)
    (F : (k : KRead) → MindState (Fin (M (member k))) (n (member k))
      (V (member k)) (Λ (member k)) → ℝ)
    (hF : ∀ k, ContDiff ℝ 2 (F k)) (R : KRead → ℝ≥0)
    (ledger : KRead → ℝ≥0 → Ω → ℝ) (cap : Set Ω)
    (Δ drift b variance : KRead → ℝ) {ε : ℝ}
    (hb : ∀ k, 0 ≤ b k) (hV : ∀ k, 0 ≤ variance k)
    (hpos : ∀ k, variance k≠0 → 0 < b k)
    (hgap : ∀ k, drift k+b k < Δ k)
    (hcaps : ∀ ω ∈ cap, ∀ k, TransactionCap E w (member k) (R k) ω)
    (hinit : ∀ ω ∈ cap, ∀ k, Δ k ≤ F k (E.observed.path (member k) 0 ω)+ledger k 0 ω)
    (ha : ∀ ω ∈ cap, ∀ k, AdverseBudget (fun t ↦
      transactionFinitePart E w (member k) (hF k) (R k) t ω+ledger k t ω-ledger k 0 ω) H (drift k))
    (henergy : ∀ ω ∈ cap, ∀ k,
      sourceEnergy H (transactionReadRow E w (member k) (hF k) (R k)) ω ≤ ENNReal.ofReal (variance k))
    (hcap : μ.real capᶜ ≤ ε)
    (P : Protocol E.observed) {K L : ℕ} (hK : K ≤ N)
    (hc : ∀ ω, (P.initial ω).holders.card=K)
    (cut : ℕ → ℝ≥0) (hcut : Monotone cut) (m : ℕ) (hH : cut m=H)
    (past : ℕ → MeasurableSpace Ω) (hsub : ∀ j, past j ≤ mΩ) (hm : Monotone past)
    (hknown : ∀ j, MeasurableSet[past (j+1)]
      (terminatedTrials N K P.holdings (fun j ↦ {ω | ∃ k t, t ≤ cut j ∧
        F k (E.observed.path (member k) t ω)+ledger k t ω ≤ 0}) j))
    (hstop : ∀ j, MeasurableSet[past j] {ω | P.holdings j ω=top N K ∨
      ∃ k t, t ≤ cut j ∧ F k (E.observed.path (member k) t ω)+ledger k t ω ≤ 0})
    (p : ℕ → ℝ) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    (hl : ∀ j, ∀ᵐ ω ∂μ, P.holdings j ω≠top N K →
      (¬∃ k t, t ≤ cut j ∧ F k (E.observed.path (member k) t ω)+ledger k t ω ≤ 0) →
      p j ≤ μ[(terminatedTrials N K P.holdings (fun j ↦ {ω | ∃ k t, t ≤ cut j ∧
        F k (E.observed.path (member k) t ω)+ledger k t ω ≤ 0}) j).indicator (1 : Ω → ℝ) | past j] ω)
    (ho : ∀ ω, (∀ k t, t ≤ H → 0 < F k (E.observed.path (member k) t ω)+ledger k t ω) →
      ∀ j < m, ∀ o ∈ P.book j ω, ∀ z, o.Legal (P.histories j ω) z → o.seller.val < o.buyer.val)
    (hL : ∀ ω, deficit N K (P.holdings 0 ω)=L) :
    μ.real {ω | P.holdings m ω≠top N K} ≤
      min 1 (bernoulliTail p m L+ε+∑ k, rowPrice (b k) (variance k)) ∧
    (∀ (d margin noise encounter T : ℝ), 0 < d →
      ((encounter ≤ T ∧ d*T+noise < margin) ↔
        encounter ≤ T ∧ T < (margin-noise)/d)) ∧
    (∀ (d margin noise T : ℝ), 0 < d → ∃ T' > T, ¬d*T'+noise < margin) := by
  have hf := result_17_19_2_L619 E w member F hF R ledger cap Δ drift b variance
    hb hV hpos hgap hcaps hinit ha henergy hcap
  let failed := fun j ↦ {ω | ∃ k t, t ≤ cut j ∧ F k (E.observed.path (member k) t ω)+ledger k t ω ≤ 0}
  have hmono : Monotone failed := by
    intro i j hij ω hω
    obtain ⟨k,t,ht,hf⟩ := hω
    exact ⟨k,t,ht.trans (hcut hij),hf⟩
  have hfail : μ.real (failed m) ≤ ε+∑ k, rowPrice (b k) (variance k) := by
    simpa only [failed,hH] using hf
  have he := P.sparse_finite hK hc failed hmono past hsub hm hknown hstop p hp hl m
    (fun ω hn ↦ ho ω (by
      intro k t ht
      exact lt_of_not_ge (fun h ↦ hn ⟨k,t,by simpa only [hH] using ht,h⟩))) hL hfail
  refine ⟨?_,fun _ _ _ _ _ hd ↦ joint_deadline hd,fun _ _ _ _ hd ↦ extra_time_loses_budget hd _⟩
  convert he using 1
  congr 1
  ring

end
end MindFormal.A617Transaction
