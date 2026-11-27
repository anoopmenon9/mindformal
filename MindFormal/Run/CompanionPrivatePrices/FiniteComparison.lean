import MindFormal.Run.CompanionPrivatePrices.AcceptedPriceChannel
import MindFormal.Run.A617Market.FiniteCertificate
import MindFormal.Run.A617Market.AuctionTransfer
import MindFormal.Tools.CompanionPrivatePrices.Calibration

set_option linter.style.header false
set_option synthInstance.maxSize 256

namespace MindFormal.CompanionPrivatePrices
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld A595Trade A617Market MarketComparisonMath
open scoped NNReal BigOperators

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω]
  {N K : ℕ} {M n : Fin N → ℕ} {V Λ : Fin N → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

namespace PriceProtocol

/-- Full guard/score/release margins for every required quote and both
assents, or every native auction slot plus queue priority. Outcomes are
derived from these inequalities; paid marks are not certificate fields. -/
def Certificate (P : PriceProtocol M K)
    (r : ObservedContinuation μ ℱ (Fin N) M n V Λ J)
    (H : ℝ≥0) (ω : Ω) (reference : Histories M) : Prop :=
  match P with
  | .bilateral offers _ => ∀ o ∈ offers, TicketDecision r H ω reference o.1
  | .auction _ _ _ => Nonempty (Auction.QueueCertificate r H ω reference)

theorem firstPaid_eq (offers : List (Ticket M × Fin K))
    (h reference : Histories M) (s : Ledger N)
    (marks : ∀ o ∈ offers, o.1.Marks h ↔ o.1.Marks reference) :
    firstPaidMark offers h s = firstPaidMark offers reference s := by
  induction offers with
  | nil => rfl
  | cons o os ih =>
    have legal : o.1.Legal h s ↔ o.1.Legal reference s := by
      simp only [Ticket.Legal, marks o List.mem_cons_self]
    by_cases hl : o.1.Legal h s
    · simp only [firstPaidMark, ite_eq_left hl, ite_eq_left (legal.mp hl)]
    · simp only [firstPaidMark, ite_eq_right hl, ite_eq_right (fun hr ↦ hl (legal.mpr hr))]
      exact ih (fun t ht ↦ marks t (List.mem_cons_of_mem _ ht))

theorem certificate_correct (P : PriceProtocol M K)
    (r : ObservedContinuation μ ℱ (Fin N) M n V Λ J)
    (H : ℝ≥0) (ω : Ω) (reference : Histories M)
    (cert : P.Certificate r H ω reference) :
    P.read (nativeHistories r H ω) = P.read reference := by
  cases P with
  | bilateral offers s =>
    exact firstPaid_eq offers _ _ s (fun o ho ↦ (cert o ho).marks)
  | auction price meaning initial =>
    obtain ⟨cert⟩ := cert
    exact congrArg (fun s ↦ ((s.2.filterMap id).head?).map Auction.Fill.paid)
      (Auction.native_full_snapshot r H ω reference cert.slot cert.priority price meaning initial)

variable [IsProbabilityMeasure μ]

theorem marked_transfer (P : PriceProtocol M K)
    (r : ObservedContinuation μ ℱ (Fin N) M n V Λ J) (H : ℝ≥0)
    (reference : Ω → Histories M) (href : Measurable reference)
    (good : Set Ω) (eps : ℝ)
    (cert : ∀ ω ∈ good, P.Certificate r H ω (reference ω))
    (bad : μ.real goodᶜ ≤ eps) :
    tv (MarkedMass.ofLaw μ (fun ω ↦ P.read (nativeHistories r H ω))
      (P.read_measurable (nativeHistories_measurable r H))).mass
      (MarkedMass.ofLaw μ (fun ω ↦ P.read (reference ω)) (P.read_measurable href)).mass ≤ eps :=
  finite_mark_tv_enclosure _ _ _ _ good
    (fun ω hω ↦ P.certificate_correct r H ω _ (cert ω hω)) eps bad

end PriceProtocol

variable {Θ : Type*} [Countable J] [IsProbabilityMeasure μ]
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- A printed finite whole-run comparison, not an existence axiom. The
one common bad-event bill must include original innovation excursions,
stochastic strips, timing/packet failures and every omitted reference writer.
All trader paths, both clocks, full pool, signed uncapped W/v, D4, normal
floor and causal world remain native. No desired winner/mark is a field.
`decisions` are the complete local inequalities that imply those marks. -/
structure NativeComparison where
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
  reference : Θ → Ω → Histories M
  measurable : ∀ θ, Measurable (reference θ)
  good : Θ → Set Ω
  epsilon : Θ → ℝ
  decisions : ∀ θ ω, ω ∈ good θ →
    (protocol θ).Certificate (experiment θ).observed horizon ω (reference θ ω)
  bad : ∀ θ, μ.real (good θ)ᶜ ≤ epsilon θ
  reserve : ∀ θ, epsilon θ < ∑ k, (MarkedMass.ofLaw μ
    (fun ω ↦ (protocol θ).read (reference θ ω))
    ((protocol θ).read_measurable (measurable θ))).mass (some k)

namespace NativeComparison
variable (D : NativeComparison (Θ := Θ) (K := K) (M := M) (n := n)
  (V := V) (Λ := Λ) (hB := hB))

def referenceMarked (θ : Θ) : MarkedMass (Option (Fin K)) :=
  MarkedMass.ofLaw μ (fun ω ↦ (D.protocol θ).read (D.reference θ ω))
    ((D.protocol θ).read_measurable (D.measurable θ))

def referenceMass (θ : Θ) (k : Fin K) : ℝ := (D.referenceMarked θ).mass (some k)

def referenceLaw (θ : Θ) : Fin K → ℝ := acceptedProbability (D.referenceMass θ)

def error (θ : Θ) : ℝ :=
  min 1 (2 * D.epsilon θ / ((∑ k, D.referenceMass θ k) - D.epsilon θ))

omit [Countable J] in
theorem native_transfer (θ : Θ) :
    0 < ∑ k, (MarkedMass.ofLaw μ
      (fun ω ↦ (D.protocol θ).read (nativeHistories (D.experiment θ).observed D.horizon ω))
      ((D.protocol θ).read_measurable (nativeHistories_measurable _ _))).mass (some k) ∧
    tv (acceptedProbability (fun k ↦ (MarkedMass.ofLaw μ
      (fun ω ↦ (D.protocol θ).read (nativeHistories (D.experiment θ).observed D.horizon ω))
      ((D.protocol θ).read_measurable (nativeHistories_measurable _ _))).mass (some k)))
      (D.referenceLaw θ) ≤ D.error θ := by
  apply Auction.native_book_conditional (μ := μ) _ _ (D.epsilon θ)
  · exact (D.protocol θ).marked_transfer _ _ _ (D.measurable θ) (D.good θ)
      (D.epsilon θ) (D.decisions θ) (D.bad θ)
  · exact D.reserve θ

/-- The native accepted channel, with its positive denominator PROVED
from the full certificate and reserve rather than supplied as success. -/
def channel : AcceptedPriceChannel (Θ := Θ) (K := K) (M := M) (n := n)
    (V := V) (Λ := Λ) (hB := hB) where
  experiment := D.experiment
  floor := D.floor
  protocol := D.protocol
  price := D.price
  distinct := D.distinct
  priced := D.priced
  packets := D.packets
  world := D.world
  horizon := D.horizon
  positive := fun θ ↦ (D.native_transfer θ).1

omit [Countable J] in
theorem tv_bound (θ : Θ) : tv (D.channel.law θ) (D.referenceLaw θ) ≤ D.error θ :=
  (D.native_transfer θ).2

omit [Countable J] in
theorem reference_probability (θ : Θ) :
    (∀ k, 0 ≤ D.referenceLaw θ k) ∧ ∑ k, D.referenceLaw θ k = 1 := by
  have he : 0 ≤ D.epsilon θ := measureReal_nonneg.trans (D.bad θ)
  have hr : 0 < ∑ k, D.referenceMass θ k := he.trans_lt (D.reserve θ)
  exact ⟨fun k ↦ div_nonneg ((D.referenceMarked θ).nonnegative _) hr.le,
    accepted_normalization _ hr⟩

omit [Countable J] in
theorem mean_bound (θ : Θ) (price : Fin K → ℝ) (lo hi : ℝ)
    (ordered : lo ≤ hi) (range : ∀ k, lo ≤ price k ∧ price k ≤ hi) :
    |priceMean (D.channel.law θ) price - priceMean (D.referenceLaw θ) price| ≤
      (hi - lo) * D.error θ :=
  (expectation_range _ _ _ (D.channel.probability θ).2
    (D.reference_probability θ).2 lo hi range).trans
      (mul_le_mul_of_nonneg_left (D.tv_bound θ) (sub_nonneg.mpr ordered))

omit [Countable J] in
theorem variance_bound (θ : Θ) (price : Fin K → ℝ) (lo hi : ℝ)
    (ordered : lo ≤ hi) (range : ∀ k, lo ≤ price k ∧ price k ≤ hi) :
    |priceVariance (D.channel.law θ) price - priceVariance (D.referenceLaw θ) price| ≤
      (hi - lo)^2 * D.error θ :=
  (variance_range _ _ _ (D.channel.probability θ).1 (D.reference_probability θ).1
    (D.channel.probability θ).2 (D.reference_probability θ).2 lo hi ordered range).trans
      (mul_le_mul_of_nonneg_left (D.tv_bound θ) (sq_nonneg _))

omit [Countable J] in
theorem separation (θ θ' : Θ)
    (gap : D.error θ + D.error θ' < tv (D.referenceLaw θ) (D.referenceLaw θ')) :
    D.channel.law θ ≠ D.channel.law θ' :=
  finite_separation (D.tv_bound θ) (D.tv_bound θ') gap

omit [Countable J] in
theorem pooling {U : Type*} [Nonempty U] (target : Θ → U)
    (gap : ∀ θ θ', target θ ≠ target θ' →
      D.error θ + D.error θ' < tv (D.referenceLaw θ) (D.referenceLaw θ')) :
    Identifies D.channel.law target := by
  apply (D.channel.recovery_iff target).mpr
  intro θ θ' equal
  by_contra different
  exact D.separation θ θ' (gap θ θ' different) equal

omit [Countable J] in
theorem fit_bound [Fintype Θ] (weight pooled rival : Θ → ℝ)
    (nonnegative : ∀ θ, 0 ≤ weight θ) (price : Fin K → ℝ) (lo hi : ℝ)
    (ordered : lo ≤ hi) (range : ∀ k, lo ≤ price k ∧ price k ≤ hi) :
    |fitGap weight D.channel.law price pooled rival -
      fitGap weight D.referenceLaw price pooled rival| ≤
      2 * ∑ θ, weight θ * |pooled θ - rival θ| * ((hi - lo) * D.error θ) :=
  fitGap_margin weight _ _ price pooled rival (fun θ ↦ (D.channel.probability θ).2)
    (fun θ ↦ (D.reference_probability θ).2) nonnegative
    (fun _ ↦ hi - lo) D.error (fun θ ↦ D.mean_bound θ price lo hi ordered range)

end NativeComparison
end
end MindFormal.CompanionPrivatePrices
