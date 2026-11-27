import MindFormal.Run.A595Trade.CompleteIto
import MindFormal.Tools.A617Transaction.ReadBudget

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option maxSynthPendingDepth 12

namespace MindFormal.A617Transaction
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld ItoFiltration A595Trade
open CountableScopeRepair.CompleteProjection
open scoped NNReal ENNReal BigOperators
attribute [local instance] Classical.decEq

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
  {H : ℝ≥0} (w : E.observed.EquationWindow hB H) (a : A)
  {F : MindState (Fin (N a)) (n a) (V a) (Λ a) → ℝ} (hF : ContDiff ℝ 2 F) (R : ℝ≥0)

def transactionState := stateLocalization (windowState E w a) R
def transactionCoordinateRow := fun i ↦ stateLocalizedRow H (windowState E w a)
  (windowState_adapted E w a) (windowState_continuous E w a) R (w.rows a i)
def transactionFV := localizedFiniteVariation (windowState E w a) R (windowFV E w a)

def transactionBound : ℝ := (exists_stateGradient_bound hF R).choose

omit [Countable J] in
theorem transactionBound_spec : ∀ i t ω,
    |stateFirst F (transactionState E w a R t ω) i| ≤ transactionBound a hF R :=
  fun i t ω ↦ (exists_stateGradient_bound hF R).choose_spec.2 _
    (stateLocalization_norm_le (windowState_continuous E w a) R t ω) i

def transactionReadRow : OriginalRow ℱ μ H J :=
  readRow H hF (stateLocalization_predictable (windowState_adapted E w a)
    (windowState_continuous E w a) R) (transactionBound_spec E w a hF R)
    (transactionCoordinateRow E w a R)

def transactionFinitePart : ℝ≥0 → Ω → ℝ :=
  readFinitePart hB H hF (stateLocalization_predictable (windowState_adapted E w a)
    (windowState_continuous E w a) R) (transactionBound_spec E w a hF R)
    (transactionCoordinateRow E w a R)

omit [Countable J] in
/-- A genuine equation-window/state-exit cap, without a physical regulator
at the artificial boundary. -/
def TransactionCap (ω : Ω) : Prop :=
  H ≤ w.time ω ∧ ω ∈ stateInitialBall (windowState E w a) R ∧
    (H : WithTop ℝ≥0) ≤ exitTime (windowState E w a) R ω

omit [Countable J] in
theorem transactionState_actual {ω : Ω} (hc : TransactionCap E w a R ω)
    {t : ℝ≥0} (ht : t ≤ H) :
    transactionState E w a R t ω=E.observed.path a t ω := by
  rw [transactionState,stateLocalization,indicator_of_mem hc.2.1,
    stoppedProcess_eq_of_le ((WithTop.coe_le_coe.mpr ht).trans hc.2.2)]
  simp only [windowState,min_eq_left ht,min_eq_left (ht.trans hc.1)]

/-- Complete writers, ordinary activity-floor push and all original cross
covariances determine the smooth read's finite part at each chosen time.
No read decomposition is an input. Artificial state stopping changes no
physical regulator and can be removed on a certified full-state tube. -/
theorem transaction_read_ito
    (hnull : ∀ S : Set Ω, μ S=0 → MeasurableSet[ℱ 0] S)
    (T : ℝ≥0) (hT : T ≤ H) :
    ∀ᵐ ω ∂μ, transactionFinitePart E w a hF R T ω=
      finiteStieltjes F (fun s ↦ transactionState E w a R (min s T) ω)
        (fun s i ↦ transactionFV E w a R i (min s T) ω) T+
      (1/2:ℝ)*finiteCovarianceTerm F T
        (fun i ↦ horizonRow hT (transactionCoordinateRow E w a R i))
        (fun s ω ↦ transactionState E w a R (min s T) ω) ω := by
  apply readFinitePart_ito hB H hF (transactionCoordinateRow E w a R)
    (localizedInitial (windowState E w a) R (E.observed.path a 0))
    (transactionFV E w a R) (transactionState E w a R)
    (stateLocalization_decomposition hB H (w.rows a) (E.observed.path a 0)
      (windowFV E w a) (windowState E w a) (windowState_adapted E w a)
      (windowState_continuous E w a) (window_decomposition E w a) R)
  · exact (((E.observed.adapted a 0).mono (ℱ.le 0)).measurable).indicator
      ((ℱ.le 0) _ (measurableSet_stateInitialBall (windowState_adapted E w a) R))
  · exact (stateLocalization_predictable (windowState_adapted E w a)
      (windowState_continuous E w a) R).stronglyAdapted
  · exact localizedFiniteVariation_continuous _ (windowFV_continuous E w a) R
  · intro i s
    exact ((localizedFiniteVariation_adapted (windowState_adapted E w a)
      (windowState_continuous E w a) (windowFV E w a) (windowFV_adapted E w hnull a)
      (windowFV_continuous E w a) R i s).mono (ℱ.le s)).measurable
  · intro i
    exact (windowFV_variation E w a i).mono fun ω hv ↦
      localizedFiniteVariation_bv _ H R i ω hv
  · exact stateLocalization_continuous (windowState_continuous E w a) R

omit [Countable J] in
/-- Ledger/instrument changes are retained literally in the finite part. -/
theorem transaction_read_accounting (ledger : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    F (transactionState E w a R t ω)+ledger t ω=
      (F (transactionState E w a R 0 ω)+ledger 0 ω)+
      (transactionFinitePart E w a hF R t ω+ledger t ω-ledger 0 ω)+
      rowCont hB H (transactionReadRow E w a hF R) t ω := by
  unfold transactionFinitePart readFinitePart transactionReadRow transactionState
  ring

omit [Countable J] in
theorem transaction_finite_zero (ω : Ω) : transactionFinitePart E w a hF R 0 ω=0 := by
  unfold transactionFinitePart readFinitePart
  rw [rowCont_zero]
  ring

theorem transaction_read_bracket (t : ℝ≥0) :
    StochasticCalculus.HasQuadraticVariationInProbabilityAt
      (rowCont hB H (transactionReadRow E w a hF R)) μ t
      (rowEnergyPath (transactionReadRow E w a hF R) t) :=
  rowCont_quadraticVariation hB H _ t

omit [Countable J] in
theorem transaction_read_survives (ledger : ℝ≥0 → Ω → ℝ) (ω : Ω)
    {Δ drift b : ℝ} (hgap : drift+b < Δ)
    (hi : Δ ≤ F (transactionState E w a R 0 ω)+ledger 0 ω)
    (ha : AdverseBudget (fun t ↦ transactionFinitePart E w a hF R t ω+
      ledger t ω-ledger 0 ω) H drift)
    (hn : ∀ t ≤ H, |rowCont hB H (transactionReadRow E w a hF R) t ω| ≤ b) :
    ∀ t ≤ H, 0 < F (transactionState E w a R t ω)+ledger t ω := by
  intro t ht
  have hv := ha.lower ht
  rw [transaction_finite_zero,zero_add,sub_self,sub_zero] at hv
  have he := transaction_read_accounting E w a hF R ledger t ω
  have hh := (abs_le.mp (hn t ht)).1
  linarith

omit [Countable J] in
theorem transaction_native_survives (ledger : ℝ≥0 → Ω → ℝ) {ω : Ω}
    (hc : TransactionCap E w a R ω) {Δ drift b : ℝ} (hgap : drift+b < Δ)
    (hi : Δ ≤ F (E.observed.path a 0 ω)+ledger 0 ω)
    (ha : AdverseBudget (fun t ↦ transactionFinitePart E w a hF R t ω+
      ledger t ω-ledger 0 ω) H drift)
    (hn : ∀ t ≤ H, |rowCont hB H (transactionReadRow E w a hF R) t ω| ≤ b) :
    ∀ t ≤ H, 0 < F (E.observed.path a t ω)+ledger t ω := by
  have hi' : Δ ≤ F (transactionState E w a R 0 ω)+ledger 0 ω := by
    rwa [transactionState_actual E w a R hc (t := 0) (show (0:ℝ≥0) ≤ H from bot_le)]
  intro t ht
  simpa only [transactionState_actual E w a R hc ht] using
    transaction_read_survives E w a hF R ledger ω hgap hi' ha hn t ht

end
end MindFormal.A617Transaction
