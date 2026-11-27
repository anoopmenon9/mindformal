import MindFormal.Run.A617Transaction.CompleteRead
import MindFormal.Tools.A617Transaction.TimedRead
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12

namespace MindFormal.A617Transaction
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld ItoFiltration A595Trade
open CountableScopeRepair.CompleteProjection
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq
variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
  {H : ℝ≥0} (w : E.observed.EquationWindow hB H) (a : A)
  {F : (Unit ⊕ CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) → ℝ) → ℝ}
  (hF : ContDiff ℝ 2 F) (R : ℝ≥0)
local instance (priority := 2000) : DecidableEq (Unit ⊕ CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) := Classical.decEq _

def timedTransactionState := clockState H (transactionState E w a R)
def timedTransactionBound : ℝ := (exists_stateGradient_bound hF ((H:ℝ)+R)).choose

omit [Countable J] in
theorem timedTransactionBound_spec : ∀ i t ω,
    |stateFirst F (timedTransactionState E w a R t ω) i| ≤ timedTransactionBound (H := H) a hF R := by
  intro i t ω
  apply (exists_stateGradient_bound hF ((H:ℝ)+R)).choose_spec.2
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro c
  cases c with
  | inl _ =>
    change ‖((min t H:ℝ≥0):ℝ)‖ ≤ (H:ℝ)+R
    rw [Real.norm_eq_abs,abs_of_nonneg (min t H).coe_nonneg]
    exact (show ((min t H:ℝ≥0):ℝ) ≤ H from min_le_right t H).trans (le_add_of_nonneg_right R.coe_nonneg)
  | inr c =>
    exact (norm_le_pi_norm (transactionState E w a R t ω) c).trans
      ((stateLocalization_norm_le (windowState_continuous E w a) R t ω).trans (le_add_of_nonneg_left H.coe_nonneg))

omit [Countable J] in
theorem timedTransactionPredictable : IsStronglyPredictable ℱ (timedTransactionState E w a R) := continuousPredictable
  (clockState_adapted H (stateLocalization_predictable (windowState_adapted E w a)
    (windowState_continuous E w a) R).stronglyAdapted)
  (clockState_continuous H (stateLocalization_continuous (windowState_continuous E w a) R))

def timedTransactionRow := readRow H hF (timedTransactionPredictable E w a R)
  (timedTransactionBound_spec E w a hF R) (clockRow H (transactionCoordinateRow E w a R))
def timedTransactionFinite := readFinitePart hB H hF (timedTransactionPredictable E w a R)
  (timedTransactionBound_spec E w a hF R) (clockRow H (transactionCoordinateRow E w a R))

theorem timed_transaction_ito
    (hnull : ∀ S : Set Ω, μ S=0 → MeasurableSet[ℱ 0] S)
    (T : ℝ≥0) (hT : T ≤ H) :
    ∀ᵐ ω ∂μ, timedTransactionFinite E w a hF R T ω=
      finiteStieltjes F (fun s ↦ timedTransactionState E w a R (min s T) ω)
        (fun s i ↦ clockFV H (transactionFV E w a R) i (min s T) ω) T+
      (1/2:ℝ)*finiteCovarianceTerm F T
        (fun i ↦ horizonRow hT (clockRow H (transactionCoordinateRow E w a R) i))
        (fun s ω ↦ timedTransactionState E w a R (min s T) ω) ω := by
  apply timed_read_ito hB H hF (transactionCoordinateRow E w a R)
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
    exact (windowFV_variation E w a i).mono fun ω hv ↦ localizedFiniteVariation_bv _ H R i ω hv
  · exact stateLocalization_continuous (windowState_continuous E w a) R

omit [Countable J] in
theorem timed_transaction_accounting (ledger : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    F (timedTransactionState E w a R t ω)+ledger t ω=
      F (timedTransactionState E w a R 0 ω)+ledger 0 ω+
      (timedTransactionFinite E w a hF R t ω+ledger t ω-ledger 0 ω)+
      rowCont hB H (timedTransactionRow E w a hF R) t ω := by
  unfold timedTransactionFinite readFinitePart timedTransactionRow timedTransactionState transactionState
  ring

omit [Countable J] in
theorem timed_transaction_survives (ledger : ℝ≥0 → Ω → ℝ) {ω : Ω}
    (hc : TransactionCap E w a R ω) {Δ drift b : ℝ} (hgap : drift+b < Δ)
    (hi : Δ ≤ F (Sum.elim (fun _ ↦ 0) (E.observed.path a 0 ω))+ledger 0 ω)
    (ha : AdverseBudget (fun t ↦ timedTransactionFinite E w a hF R t ω+ledger t ω-ledger 0 ω) H drift)
    (hn : ∀ t ≤ H, |rowCont hB H (timedTransactionRow E w a hF R) t ω| ≤ b) :
    ∀ t ≤ H, 0 < F (Sum.elim (fun _ ↦ (t:ℝ)) (E.observed.path a t ω))+ledger t ω := by
  have hz : timedTransactionFinite E w a hF R 0 ω=0 := by
    unfold timedTransactionFinite readFinitePart
    rw [rowCont_zero]
    ring
  intro t ht
  have hv := ha.lower ht
  rw [hz,zero_add,sub_self,sub_zero] at hv
  have he := timed_transaction_accounting E w a hF R ledger t ω
  have hs (s : ℝ≥0) (hs : s ≤ H) : timedTransactionState E w a R s ω=
      Sum.elim (fun _ ↦ (s:ℝ)) (E.observed.path a s ω) := by
    unfold timedTransactionState clockState
    rw [min_eq_left hs,transactionState_actual E w a R hc hs]
  rw [hs t ht,hs 0 bot_le] at he
  simp only [NNReal.coe_zero] at he
  have hh := (abs_le.mp (hn t ht)).1
  linarith

end
end MindFormal.A617Transaction
