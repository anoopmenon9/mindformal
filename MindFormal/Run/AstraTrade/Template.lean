import MindFormal.Run.AstraTrade.World
import MindFormal.Run.GroupsWorld.ConditionalComposition
import MindFormal.Run.GroupsWorld.ConditionalSurvival
import MindFormal.Run.CountableContinuationRepair.SharpNative
set_option linter.style.header false

/-!
F4's independent Astra shared contract.

TAKES: a supplied complete native experiment on its original finite Brownian
ground; heterogeneous admitted members, zero-floor activity and unbounded
W/v; a public finite meeting/price calendar, actual first-act meanings and
feasible initial cash/inventory. A reference comparison certificate is supplied
only by consumers that assert a protected ranking. It concerns the actual
first eligible acts on every incoming branch. A sufficient race adapter checks
native release, qualification, all rivals and the earlier history; the general
comparison interface also admits ties and timeouts.

PROVIDES: mechanical first-assent settlement, inventory/cash conservation,
nonnegative balances, a constructed measurable strict-past receipt world for
any declared bounded sensory packets, and complete native interaction records
with both clocks, paths, original pushes, input receipts and paid ledger marks.
The installed conditional kernels/tower and survival interfaces apply to these
same records. On protected complete sweeps, the rank proof derives the finite
endpoint. Gain, both II writers, every III kind/rate, D4 traces, refractory
releases, focus pulses and their expiry are the supplied run's actual dynamics.

INSTANTIATION: select Protocol/calendar/label meanings, use receiptWorld for a
constructed public ledger-driven program (or the given experiment's own causal
world), and prove Reference and Certified only for the required finite route.
For games/messages/group reads, instantiate the packet function and the native
Decision interface without a reference order. A supplied complete experiment
is the printed conditional hypothesis, never an asserted general solver. The
separate Example/AstraTrade construction supplies the active symmetric arm.
-/

namespace MindFormal.AstraTrade
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open scoped NNReal

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {N P : ℕ}
  {C n : Fin N → ℕ} {V Λ : Fin N → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := Fin N) (N := C) (n := n) (V := V) (Λ := Λ) hB)

structure Template (P : ℕ) where
  sourceFinite : Finite J
  floor : ∀ a, CountableContinuationRepair.OrdinaryFloor E a
  protocol : Protocol (C := C) P

namespace Template
variable {E} (T : Template E P)

def endpoint (ω : Ω) : Ledger N :=
  T.protocol.state E.observed ω (sweepBudget T.protocol.initial)

theorem endpoint_history (ω : Ω) : T.endpoint ω =
    T.protocol.historyLedger
      ((List.range (sweepBudget T.protocol.initial)).flatMap T.protocol.calendar)
      (fun a ↦ (E.observed.records T.protocol.horizon ω a false).val) := by
  unfold endpoint Protocol.state
  rw [route_flatten]
  unfold Protocol.historyLedger
  rw [List.map_flatMap]
  rfl

theorem measurable_endpoint : Measurable T.endpoint := by
  have hh : Measurable (fun ω a ↦
      (E.observed.records T.protocol.horizon ω a false).val) := by
    apply Measurable.of_eval
    intro a
    exact measurable_subtype_coe.comp ((measurable_pi_apply false).comp
      ((measurable_pi_apply a).comp
        ((E.observed.measurable_records T.protocol.horizon).mono (ℱ.le _) le_rfl)))
  have he : T.endpoint = fun ω ↦ T.protocol.historyLedger
      ((List.range (sweepBudget T.protocol.initial)).flatMap T.protocol.calendar)
      (fun a ↦ (E.observed.records T.protocol.horizon ω a false).val) :=
    funext (T.endpoint_history)
  rw [he]
  exact (T.protocol.measurable_historyLedger _).comp hh

/-- A standard Borel mark retaining both owned units and every cash balance. -/
def endpointCode (ω : Ω) : Finset (Fin N) × (Fin N → ℝ) :=
  ((T.endpoint ω).owners, (T.endpoint ω).cash)

theorem measurable_endpointCode : Measurable T.endpointCode :=
  (measurable_owners.comp T.measurable_endpoint).prodMk
    (measurable_cash.comp T.measurable_endpoint)

theorem reaches (R : T.protocol.Reference) (ω : Ω)
    (hc : T.protocol.Certified (r := E.observed) R ω) :
    ∀ a, a ∈ (T.endpoint ω).owners ↔ N - T.protocol.initial.owners.card ≤ a.val :=
  hc.holders

theorem conserved (ω : Ω) :
    (T.endpoint ω).owners.card = T.protocol.initial.owners.card ∧
    (∑ a, (T.endpoint ω).cash a) = ∑ a, T.protocol.initial.cash a ∧
    ∀ a, 0 ≤ (T.endpoint ω).cash a :=
  T.protocol.conservation (r := E.observed) ω _

/-- Complete output-marked interaction through the declared route horizon.
The terminal ledger is marked at that same horizon, never before its payments.
The original path, signed push, sensory input, both clocks and absent marks remain. -/
def interaction (entry : Ω → ℝ≥0) (entryBefore deadlineClosed : Bool) (ω : Ω) :=
  E.observed.offerRecord entry (fun _ ↦ T.protocol.horizon) T.endpointCode
    entryBefore deadlineClosed ω

theorem measurable_interaction {entry : Ω → ℝ≥0}
    (ha : Measurable entry) (entryBefore deadlineClosed : Bool) :
    Measurable (T.interaction entry entryBefore deadlineClosed) :=
  E.observed.measurable_offerRecord ha measurable_const T.measurable_endpointCode _ _

/-- The joint law retains the selected entering context and the whole native
interaction. No product of marginal assent probabilities is introduced. -/
theorem interaction_jointlaw {X : Type*} [MeasurableSpace X]
    (c : E.observed.InputCoding) {enter : Ω → X} {entry : Ω → ℝ≥0}
    (he : Measurable enter) (ha : Measurable entry) (entryBefore deadlineClosed : Bool) :
    (μ.map enter) ⊗ₘ E.observed.offerKernel c enter entry
      (fun _ ↦ T.protocol.horizon) T.endpointCode
      entryBefore deadlineClosed =
      μ.map (fun ω ↦ (enter ω, T.interaction entry entryBefore deadlineClosed ω)) :=
  E.observed.offerKernel_jointlaw c he ha measurable_const T.measurable_endpointCode _ _

/-- The world reads exactly the strict past, including at native switches;
there is no simultaneous act/input equation hidden in the ledger adapter. -/
theorem causal_receipts (t : ℝ≥0) (ω : Ω) :
    E.observed.input t ω = E.receipts.emit t
      (fun a ↦ actionPast t (E.observed.records ⌈t⌉₊ ω a false).val) ω :=
  E.receipts.actual t ω

theorem actual_pulses {t H : ℝ≥0} (ht : t ≤ H) (ω : Ω) :
    E.observed.rawMode t ω = fun a ↦
      residualPulse (E.observed.pulseRemaining a ω) ((E.observed.member a).pause true)
        (E.observed.records H ω a true).val t :=
  E.observed.rawMode_horizon ht ω

end Template
end
end MindFormal.AstraTrade
