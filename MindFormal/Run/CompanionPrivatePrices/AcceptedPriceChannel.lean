import MindFormal.Run.CompanionTransactions.MarketInterface
import MindFormal.Run.A617Market.AuctionFull
import MindFormal.Run.A674GeneralNoise.Continuation
import MindFormal.Tools.CompanionPrivatePrices.Information

set_option linter.style.header false
set_option synthInstance.maxSize 256

namespace MindFormal.CompanionPrivatePrices
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld A595Trade A617Market
open scoped NNReal BigOperators

/-- The declared price-only instrument. Bilateral tickets require the actual
two first assents and feasible sequential settlement. Auction fills use every
native submission, cancellation and off-turn act, with escrow and priority.
The first paid mark is one instrument; the public book is a different one. -/
inductive PriceProtocol {N : ℕ} (M : Fin N → ℕ) (K : ℕ) where
  | bilateral (offers : List (Ticket M × Fin K)) (ledger : Ledger N)
  | auction (price : Fin K → ℝ) (meaning : (a : Fin N) → Fin (M a) → Auction.Message (Fin K))
      (initial : Auction.Book (Fin N) (Fin K))

namespace PriceProtocol
variable {N K : ℕ} {M : Fin N → ℕ}

/-- The code denotes the actual paid money price. An injective grid in
the channel rules out smuggling ticket or owner labels into a price mark. -/
def Priced (P : PriceProtocol M K) (grid : Fin K → ℝ) : Prop :=
  match P with
  | .bilateral offers _ => ∀ o ∈ offers, o.1.price = grid o.2
  | .auction price _ _ => price = grid

def Snapshot (P : PriceProtocol M K) : Type :=
  match P with
  | .bilateral _ _ => Ledger N × List ℝ
  | .auction _ _ _ => Auction.Book (Fin N) (Fin K) ×
      List (Option (Auction.Fill (Fin N) (Fin K)))

/-- The same sequential feasible ledger or complete auction book is used
for returned sensory/dividend packets and the price instrument. -/
def snapshot (P : PriceProtocol M K) (h : Histories M) : P.Snapshot :=
  match P with
  | .bilateral offers ledger =>
      (Ticket.run (offers.map Prod.fst) h ledger,
        Ticket.paidPrices (offers.map Prod.fst) h ledger)
  | .auction price meaning initial => Auction.fullSnapshot price meaning initial h

def read (P : PriceProtocol M K) (h : Histories M) : Option (Fin K) :=
  match P with
  | .bilateral offers ledger => firstPaidMark offers h ledger
  | .auction price meaning initial =>
      (((Auction.fullSnapshot price meaning initial h).2.filterMap id).head?).map Auction.Fill.paid

theorem read_measurable {Ξ : Type*} [MeasurableSpace Ξ]
    (P : PriceProtocol M K) {h : Ξ → Histories M} (hh : Measurable h) :
    Measurable (fun x ↦ P.read (h x)) := by
  cases P with
  | bilateral offers ledger =>
    classical
    exact firstPaidMark_measurable hh
      (s := fun _ ↦ ledger) ⟨fun i ↦ by by_cases h : i.val ∈ ledger.holders <;> simp [h],
        fun _ ↦ measurable_const⟩ offers
  | auction price meaning initial =>
    exact Auction.full_read_measurable hh price meaning initial
      (fun s ↦ ((s.2.filterMap id).head?).map Auction.Fill.paid)

theorem bilateral_actual (offers : List (Ticket M × Fin K)) (ledger : Ledger N)
    (grid : Fin K → ℝ) (prices : ∀ o ∈ offers, o.1.price = grid o.2) (h : Histories M) :
    ((PriceProtocol.bilateral offers ledger).read h).map grid =
      (Ticket.paidPrices (offers.map Prod.fst) h ledger).head? :=
  firstPaidMark_price grid offers prices h ledger

end PriceProtocol

variable {Ω Θ J : Type*} [mΩ : MeasurableSpace Ω] [Countable J]
  {N K : ℕ} {M n : Fin N → ℕ} {V Λ : Fin N → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- A channel is computed from complete admitted runs on their original
finite Brownian ground. All I--V, D4, the zero activity floor, uncapped W/v,
both clocks and causal receipts remain in `experiment`. Positive acceptance
is the printed conditioning premise, not a manufactured successful seed. -/
structure AcceptedPriceChannel where
  experiment : Θ → CompleteExperiment (A := Fin N) (N := M) (n := n)
    (V := V) (Λ := Λ) hB
  floor : ∀ θ, A674GeneralNoise.FloorOnly (experiment θ)
  protocol : Θ → PriceProtocol M K
  price : Fin K → ℝ
  distinct : Function.Injective price
  priced : ∀ θ, (protocol θ).Priced price
  packets : (θ : Θ) → ℝ≥0 → (protocol θ).Snapshot → Ω → GroupInput (Fin N) M
  world : ∀ θ t h ω, (experiment θ).receipts.emit t h ω =
    packets θ t ((protocol θ).snapshot h) ω
  horizon : ℝ≥0
  positive : ∀ θ, 0 < ∑ k, (MarkedMass.ofLaw μ
    (fun ω ↦ (protocol θ).read (nativeHistories (experiment θ).observed horizon ω))
    ((protocol θ).read_measurable (nativeHistories_measurable _ _))).mass (some k)

namespace AcceptedPriceChannel
variable (C : AcceptedPriceChannel (Θ := Θ) (K := K) (M := M) (n := n)
  (V := V) (Λ := Λ) (hB := hB))

def mark (θ : Θ) (ω : Ω) : Option (Fin K) :=
  (C.protocol θ).read (nativeHistories (C.experiment θ).observed C.horizon ω)

omit [Countable J] in
theorem mark_measurable (θ : Θ) : Measurable (C.mark θ) :=
  (C.protocol θ).read_measurable (nativeHistories_measurable _ _)

def marked (θ : Θ) : MarkedMass (Option (Fin K)) :=
  MarkedMass.ofLaw μ (C.mark θ) (C.mark_measurable θ)

def mass (θ : Θ) (k : Fin K) : ℝ := (C.marked θ).mass (some k)

def law (θ : Θ) (k : Fin K) : ℝ := C.mass θ k / ∑ j, C.mass θ j

omit [Countable J] in
theorem mark_price_injective : Function.Injective (Option.map C.price) := by
  intro x y h
  cases x <;> cases y <;> simp_all only [Option.map_none, Option.map_some,
    Option.some.injEq, reduceCtorEq]
  exact C.distinct h

omit [Countable J] in
/-- Literal returned-input equality: the market read is bound to the
experiment's actual causal world, not an unrelated external book. The
specified packets may contain signals, dividends, refusals and public prices. -/
theorem actual_input (θ : Θ) (t : ℝ≥0) (ω : Ω) :
    (C.experiment θ).observed.input t ω = C.packets θ t
      ((C.protocol θ).snapshot (fun a ↦ actionPast t
        (((C.experiment θ).observed.records ⌈t⌉₊ ω a false).val))) ω := by
  rw [(C.experiment θ).receipts.actual, C.world]

omit [Countable J] in
theorem probability (θ : Θ) : (∀ k, 0 ≤ C.law θ k) ∧ ∑ k, C.law θ k = 1 := by
  exact ⟨fun k ↦ div_nonneg ((C.marked θ).nonnegative _) (C.positive θ).le,
    MarketComparisonMath.accepted_normalization (C.mass θ) (C.positive θ)⟩

omit [Countable J] in
/-- PM1.4 for the declared finite encounter: actual accepted mass divided
by actual trade mass. This is neither calendar occupation nor a random
histogram's expected ratio; no invariant occupation is asserted. -/
theorem actual_ratio (θ : Θ) (k : Fin K) :
    C.law θ k = μ.real {ω | C.mark θ ω = some k} /
      (1 - μ.real {ω | C.mark θ ω = none}) := by
  have total := (C.marked θ).total
  rw [Fintype.sum_option] at total
  have atom (z : Option (Fin K)) :
      (C.marked θ).mass z = μ.real {ω | C.mark θ ω = z} := by
    rfl
  have denom : (∑ j, C.mass θ j) = 1 - μ.real {ω | C.mark θ ω = none} := by
    simpa only [Fintype.sum_option, mass, atom] using
      (show (∑ j, (C.marked θ).mass (some j)) = 1 - (C.marked θ).mass none by linarith)
  rw [law, denom, mass, atom]

omit [Countable J] in
theorem recovery_iff {U : Type*} [Nonempty U] (target : Θ → U) :
    Identifies C.law target ↔ ∀ θ θ', C.law θ = C.law θ' → target θ = target θ' :=
  identifies_iff C.law target

omit [Countable J] in
theorem obstruction {U : Type*} (target : Θ → U) (θ θ' : Θ)
    (equal : C.law θ = C.law θ') (different : target θ ≠ target θ') :
    ¬ Identifies C.law target := equal_channel_obstruction C.law target equal different

end AcceptedPriceChannel
end
end MindFormal.CompanionPrivatePrices
