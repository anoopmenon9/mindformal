import MindTag
import MindFormal.Run.A617Transaction.TimedRead
import MindFormal.Run.A595Trade.Contracts

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option maxSynthPendingDepth 12

namespace MindFormal.A617Transaction
noncomputable section
open MeasureTheory ProbabilityTheory GroupsWorld A595Trade Set
open CountableScopeRepair.CompleteProjection CountableScopeRepair
open scoped NNReal ENNReal BigOperators
attribute [local instance] Classical.decEq

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
  {H : ℝ≥0} (w : E.observed.EquationWindow hB H)

local instance (priority := 2000) (a : A) :
    DecidableEq (Unit ⊕ CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) := Classical.decEq _

/-- The time-dependent part of TR4.1--2. The complete equation window
also supplies the time-coordinate decomposition. Its Stieltjes term is the
ordinary time integral by clock_integral, while all spatial Hessian terms,
floor push and ledger changes remain in the adverse variation. -/
@[clause "17.19" 1]
theorem result_17_19_1_timed_L619 (a : A)
    {F : (Unit ⊕ CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) → ℝ) → ℝ}
    (hF : ContDiff ℝ 2 F) (R : ℝ≥0)
    (hnull : ∀ S : Set Ω, μ S=0 → MeasurableSet[ℱ 0] S) :
    (∀ T (hT : T ≤ H), ∀ᵐ ω ∂μ, timedTransactionFinite E w a hF R T ω=
      finiteStieltjes F (fun s ↦ timedTransactionState E w a R (min s T) ω)
        (fun s i ↦ clockFV H (transactionFV E w a R) i (min s T) ω) T+
      (1/2:ℝ)*finiteCovarianceTerm F T
        (fun i ↦ horizonRow hT (clockRow H (transactionCoordinateRow E w a R) i))
        (fun s ω ↦ timedTransactionState E w a R (min s T) ω) ω) ∧
    (∀ t, StochasticCalculus.HasQuadraticVariationInProbabilityAt
      (rowCont hB H (timedTransactionRow E w a hF R)) μ t
      (rowEnergyPath (timedTransactionRow E w a hF R) t)) ∧
    (∀ (ledger : ℝ≥0 → Ω → ℝ) ω (Δ drift b : ℝ), TransactionCap E w a R ω → drift+b < Δ →
      Δ ≤ F (Sum.elim (fun _ ↦ 0) (E.observed.path a 0 ω))+ledger 0 ω →
      AdverseBudget (fun t ↦ timedTransactionFinite E w a hF R t ω+ledger t ω-ledger 0 ω) H drift →
      (∀ t ≤ H, |rowCont hB H (timedTransactionRow E w a hF R) t ω| ≤ b) →
      ∀ t ≤ H, 0 < F (Sum.elim (fun _ ↦ (t:ℝ)) (E.observed.path a t ω))+ledger t ω) :=
  ⟨timed_transaction_ito E w a hF R hnull,
    fun t ↦ rowCont_quadraticVariation hB H _ t,
    fun ledger _ _ _ _ hc ↦ timed_transaction_survives E w a hF R ledger hc⟩

omit [Countable J] in
/-- TR4.2 for arbitrary finite complete smooth reads, possibly from
different members, with every original correlation retained. The common
cap failure is paid once. A zero bracket permits zero allowance. -/
@[clause "17.19" 2]
theorem result_17_19_2_timed_L619 {K : Type*} [Fintype K] (member : K → A)
    (F : (k : K) → (Unit ⊕ CoordinateIndex (Fin (N (member k))) (n (member k))
      (V (member k)) (Λ (member k)) → ℝ) → ℝ)
    (hF : ∀ k, ContDiff ℝ 2 (F k)) (R : K → ℝ≥0)
    (ledger : K → ℝ≥0 → Ω → ℝ) (cap : Set Ω)
    (Δ drift b variance : K → ℝ) {ε : ℝ}
    (hb : ∀ k, 0 ≤ b k) (hV : ∀ k, 0 ≤ variance k)
    (hpos : ∀ k, variance k≠0 → 0 < b k)
    (hgap : ∀ k, drift k+b k < Δ k)
    (hcaps : ∀ ω ∈ cap, ∀ k, TransactionCap E w (member k) (R k) ω)
    (hinit : ∀ ω ∈ cap, ∀ k,
      Δ k ≤ F k (Sum.elim (fun _ ↦ 0) (E.observed.path (member k) 0 ω))+ledger k 0 ω)
    (ha : ∀ ω ∈ cap, ∀ k, AdverseBudget (fun t ↦
      timedTransactionFinite E w (member k) (hF k) (R k) t ω+ledger k t ω-ledger k 0 ω) H (drift k))
    (henergy : ∀ ω ∈ cap, ∀ k,
      sourceEnergy H (timedTransactionRow E w (member k) (hF k) (R k)) ω ≤ ENNReal.ofReal (variance k))
    (hcap : μ.real capᶜ ≤ ε) :
    μ.real {ω | ∃ k t, t ≤ H ∧ F k (Sum.elim (fun _ ↦ (t:ℝ)) (E.observed.path (member k) t ω))+ledger k t ω ≤ 0} ≤
      ε+∑ k, rowPrice (b k) (variance k) := by
  apply complete_read_battery hB H
    (fun k ↦ timedTransactionRow E w (member k) (hF k) (R k))
    (fun k t ω ↦ F k (Sum.elim (fun _ ↦ (t:ℝ)) (E.observed.path (member k) t ω))+ledger k t ω)
    (fun k t ω ↦ timedTransactionFinite E w (member k) (hF k) (R k) t ω+ledger k t ω-ledger k 0 ω)
    cap Δ drift b variance hb hV hpos hgap hinit _ _ henergy hcap
  · intro ω hc k t ht
    have hh := (ha ω hc k).lower ht
    have hz : timedTransactionFinite E w (member k) (hF k) (R k) 0 ω=0 := by
      unfold timedTransactionFinite readFinitePart
      rw [rowCont_zero]
      ring
    simpa only [hz,zero_add,sub_self,sub_zero] using hh
  · apply Filter.Eventually.of_forall
    intro ω hc k t ht
    have he := timed_transaction_accounting E w (member k) (hF k) (R k) (ledger k) t ω
    have hs (s : ℝ≥0) (hs : s ≤ H) : timedTransactionState E w (member k) (R k) s ω=
        Sum.elim (fun _ ↦ (s:ℝ)) (E.observed.path (member k) s ω) := by
      unfold timedTransactionState clockState
      rw [min_eq_left hs,transactionState_actual E w (member k) (R k) (hcaps ω hc k) hs]
    simpa only [hs t ht,hs 0 bot_le,NNReal.coe_zero] using he

end
end MindFormal.A617Transaction
