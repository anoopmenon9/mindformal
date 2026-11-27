import MindTag
import MindFormal.Run.A617Transaction.CompleteRead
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

/-- TR4.1--2: the complete smooth read's original-source decomposition,
Hessian/cross-variation and ordinary floor Stieltjes contribution are
derived from the given complete experiment. Literal ledger increments
enter the adverse variation. The full-state Lipschitz alternative and
finite event accounting are the installed F4 laws. -/
@[clause "17.19" 1]
theorem result_17_19_1_L619
    (hnull : ∀ S : Set Ω, μ S=0 → MeasurableSet[ℱ 0] S) (a : A)
    {F : MindState (Fin (N a)) (n a) (V a) (Λ a) → ℝ}
    (hF : ContDiff ℝ 2 F) (R : ℝ≥0) :
    (∀ T (hT : T ≤ H), ∀ᵐ ω ∂μ, transactionFinitePart E w a hF R T ω=
      finiteStieltjes F (fun s ↦ transactionState E w a R (min s T) ω)
        (fun s i ↦ transactionFV E w a R i (min s T) ω) T+
      (1/2:ℝ)*finiteCovarianceTerm F T
        (fun i ↦ horizonRow hT (transactionCoordinateRow E w a R i))
        (fun s ω ↦ transactionState E w a R (min s T) ω) ω) ∧
    (∀ t, StochasticCalculus.HasQuadraticVariationInProbabilityAt
      (rowCont hB H (transactionReadRow E w a hF R)) μ t
      (rowEnergyPath (transactionReadRow E w a hF R) t)) ∧
    (∀ (ledger : ℝ≥0 → Ω → ℝ) ω (Δ drift b : ℝ), TransactionCap E w a R ω → drift+b < Δ →
      Δ ≤ F (E.observed.path a 0 ω)+ledger 0 ω →
      AdverseBudget (fun t ↦ transactionFinitePart E w a hF R t ω+ledger t ω-ledger 0 ω) H drift →
      (∀ t ≤ H, |rowCont hB H (transactionReadRow E w a hF R) t ω| ≤ b) →
      ∀ t ≤ H, 0 < F (E.observed.path a t ω)+ledger t ω) ∧
    LipschitzReadLaw ∧ EventReadLaw := by
  exact ⟨transaction_read_ito E w a hF R hnull,transaction_read_bracket E w a hF R,
    fun ledger _ _ _ _ hc ↦ transaction_native_survives E w a hF R ledger hc,
    LipschitzReadLaw_proved,EventReadLaw_proved⟩

omit [Countable J] in
/-- TR4.2 for arbitrary finite complete smooth reads, possibly from
different members, with every original correlation retained. The common
cap failure is paid once. A zero bracket permits zero allowance. -/
@[clause "17.19" 2]
theorem result_17_19_2_L619 {K : Type*} [Fintype K] (member : K → A)
    (F : (k : K) → MindState (Fin (N (member k))) (n (member k))
      (V (member k)) (Λ (member k)) → ℝ)
    (hF : ∀ k, ContDiff ℝ 2 (F k)) (R : K → ℝ≥0)
    (ledger : K → ℝ≥0 → Ω → ℝ) (cap : Set Ω)
    (Δ drift b variance : K → ℝ) {ε : ℝ}
    (hb : ∀ k, 0 ≤ b k) (hV : ∀ k, 0 ≤ variance k)
    (hpos : ∀ k, variance k≠0 → 0 < b k)
    (hgap : ∀ k, drift k+b k < Δ k)
    (hcaps : ∀ ω ∈ cap, ∀ k, TransactionCap E w (member k) (R k) ω)
    (hinit : ∀ ω ∈ cap, ∀ k,
      Δ k ≤ F k (E.observed.path (member k) 0 ω)+ledger k 0 ω)
    (ha : ∀ ω ∈ cap, ∀ k, AdverseBudget (fun t ↦
      transactionFinitePart E w (member k) (hF k) (R k) t ω+ledger k t ω-ledger k 0 ω) H (drift k))
    (henergy : ∀ ω ∈ cap, ∀ k,
      sourceEnergy H (transactionReadRow E w (member k) (hF k) (R k)) ω ≤ ENNReal.ofReal (variance k))
    (hcap : μ.real capᶜ ≤ ε) :
    μ.real {ω | ∃ k t, t ≤ H ∧ F k (E.observed.path (member k) t ω)+ledger k t ω ≤ 0} ≤
      ε+∑ k, rowPrice (b k) (variance k) := by
  apply complete_read_battery hB H
    (fun k ↦ transactionReadRow E w (member k) (hF k) (R k))
    (fun k t ω ↦ F k (E.observed.path (member k) t ω)+ledger k t ω)
    (fun k t ω ↦ transactionFinitePart E w (member k) (hF k) (R k) t ω+ledger k t ω-ledger k 0 ω)
    cap Δ drift b variance hb hV hpos hgap hinit _ _ henergy hcap
  · intro ω hc k t ht
    have hh := (ha ω hc k).lower ht
    simpa only [transaction_finite_zero,zero_add,sub_self,sub_zero] using hh
  · apply Filter.Eventually.of_forall
    intro ω hc k t ht
    have he := transaction_read_accounting E w (member k) (hF k) (R k) (ledger k) t ω
    simpa only [transactionState_actual E w (member k) (R k) (hcaps ω hc k) ht,
      transactionState_actual E w (member k) (R k) (hcaps ω hc k) (t := 0) (show (0:ℝ≥0) ≤ H from bot_le)] using he

end
end MindFormal.A617Transaction
