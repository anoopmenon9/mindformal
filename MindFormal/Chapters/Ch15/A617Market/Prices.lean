import MindTag
import MindFormal.Run.A617Market.Marks
import MindFormal.Run.A595Trade.FinitePrice

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Market
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld A595Trade MarketComparisonMath
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {N K : ℕ}
  {M n : Fin N → ℕ} {V Λ : Fin N → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  (r : ObservedContinuation μ ℱ (Fin N) M n V Λ J)

/-- 18.11.3, L618. P: the complete native market's finite opportunity, all represented price tickets, random entering cash/inventory, actual first native records and any measurable full entering-state read. H: the stated invariant component supplies this entering law when a stationary interpretation is used; positive accepted mass and finite positive mean duration. C: each actual paid mass equals its entering-law integral of the constructed conditional row, the accepted law is their normalized ratio, and normalizing calendar trade rates cancels mean duration. No acceptance, independent assent, transition kernel, invariant existence or convergence is assumed as a conclusion. All refusals and unaffordable tickets remain no-trade marks. -/
@[clause "18.11" 3]
theorem result_18_11_3_L618 {X : Type*} [MeasurableSpace X]
    (enter : Ω → X) (he : Measurable enter) (H : ℝ≥0)
    (offers : List (Ticket M × Fin K)) (s : Ω → Ledger N) (hs : LedgerMeasurable s)
    (duration : ℝ) (hd : 0 < duration)
    (ha : 0 < ∑ k, paidMass r H offers s hs k) :
    (∀ k, paidMass r H offers s hs k=
      ∫ x, paidRow r enter H offers s (fun z ↦ decide (z=some k)) x ∂μ.map enter) ∧
    (∑ k, acceptedProbability (paidMass r H offers s hs) k)=1 ∧
    (∀ k, acceptedProbability (paidMass r H offers s hs) k=
      ((∫ x, paidRow r enter H offers s (fun z ↦ decide (z=some k)) x ∂μ.map enter)/duration)/
        ((∑ j, paidMass r H offers s hs j)/duration)) := by
  refine ⟨paidMass_eq_row r enter he H offers s hs,accepted_normalization _ ha,fun k ↦ ?_⟩
  rw [← paidMass_eq_row r enter he H offers s hs k]
  unfold acceptedProbability
  field_simp

/-- 18.11.30, L618. P: actual joint native price-mark masses on a represented finite grid, computed from legal first marks and the entering ledger. H: positive total acceptance. C: zero accepted-price variance is equivalent to all positive accepted weight lying at one price; zero-weight displayed prices and duplicate labels cause no exception. This characterizes the paid law, without asserting native certainty from a one-price reference. -/
@[clause "18.11" 30]
theorem result_18_11_30_L618 (H : ℝ≥0) (offers : List (Ticket M × Fin K))
    (s : Ω → Ledger N) (hs : LedgerMeasurable s) (grid : Fin K → ℝ)
    (ha : 0 < ∑ k, paidMass r H offers s hs k) :
    priceVariance (acceptedProbability (paidMass r H offers s hs)) grid=0 ↔
      ∃ p : ℝ, ∀ k, 0 < paidMass r H offers s hs k → grid k=p :=
  variance_zero_iff_one_price _ grid (paidMass_nonneg r H offers s hs) ha

section Clearing
variable (P : Protocol r) {q : ℕ}
  (hq : 0 < q) (hqN : q < N) (ω : Ω)
  (hc : (P.initial ω).holders.card=q) (c b : ℕ → ℝ)
  (hcpos : ∀ i < N, 0 < c i) (hb : StrictMonoOn b (Iio N)) (price : ℝ)
  (hprice : b (N-q-1) < price ∧ price < b (N-q))
  (hp : ∀ m < missing (top N q) (P.initial ω).holders, ∀ o ∈ P.book m ω, o.price=price)
  (hcomparison : ∀ m < missing (top N q) (P.initial ω).holders, ∀ o ∈ P.book m ω,
    ∀ z, o.Legal (P.histories m ω) z →
      bundleUtility (c o.seller.val) (b o.seller.val) true (z.cash o.seller) <
        bundleUtility (c o.seller.val) (b o.seller.val) false (z.cash o.seller+o.price) ∧
      bundleUtility (c o.buyer.val) (b o.buyer.val) false (z.cash o.buyer) <
        bundleUtility (c o.buyer.val) (b o.buyer.val) true (z.cash o.buyer-o.price))
  (hcover : ∀ m < missing (top N q) (P.initial ω).holders, P.PairCoverage m ω)

include hq hqN hc hcpos hb hprice hp hcomparison hcover

omit [IsProbabilityMeasure μ] in
/-- 18.11.31, L618. P: PM2's finite strict-order, positive-money, common-price corner in the complete native F4 protocol. H: the price lies strictly between the two marginal cutoffs; each feasible executed ticket has the stated complete seller/buyer comparison, and the finite sweeps cover every funded improving pair by actual native quote/assent margins. C: the endpoint holders are exactly the top q. Coverage, all output rivals, earlier acts, affordability and original records retain F4's complete scope. This is a finite allocation conclusion; it asserts no stationary trading flow. -/
@[clause "18.11" 31]
theorem result_18_11_31_L618 :
    P.holdings (missing (top N q) (P.initial ω).holders) ω=top N q :=
  (P.learned_price_sweeps hq hqN ω hc c b hcpos hb price hprice hp hcomparison hcover).1

omit [IsProbabilityMeasure μ] in
/-- 18.11.32, L618. P/H: the same complete finite PM2 strict clearing corner. C: gross completed quantity is exactly the initial number of missing top holders, every paid price equals the common price, and each final cash change equals price times that person's decrease in ownership. The quantity is gross finite reassignment, not ongoing stationary flow or net turnover. -/
@[clause "18.11" 32]
theorem result_18_11_32_L618 :
    let Q := missing (top N q) (P.initial ω).holders
    P.gross Q ω=Q ∧ P.prices Q ω=List.replicate Q price ∧
      (∀ i, (P.state Q ω).cash i-(P.initial ω).cash i=
        price*(unitHolding (P.initial ω).holders i.val-unitHolding (top N q) i.val)) :=
  (P.learned_price_sweeps hq hqN ω hc c b hcpos hb price hprice hp hcomparison hcover).2
end Clearing

section Reserve
variable (H : ℝ≥0) (offers : List (Ticket M × Fin K))
  (s : Ω → Ledger N) (hs : LedgerMeasurable s)
  (reference : MarkedMass (Option (Fin K))) (eps : ℝ)
  (he : tv (firstPaidMass r H offers s hs).mass reference.mass ≤ eps)
  (reserve : eps < ∑ k, reference.mass (some k))

include he reserve

/-- 18.11.34, L618. P: the complete finite native paid-price mark, including no trade, and its certified reference mark. H: their full mark TV error is at most epsilon and reference accepted mass strictly exceeds epsilon. C: actual acceptance is positive and conditioning costs at most min(1,2 epsilon/(reference acceptance-epsilon)). No denominator is dropped; the reference can be dependent and have zero mass at individual prices. -/
@[clause "18.11" 34]
theorem result_18_11_34_L618 :
    0 < ∑ k, paidMass r H offers s hs k ∧
      tv (acceptedProbability (paidMass r H offers s hs))
        (acceptedProbability (fun k ↦ reference.mass (some k))) ≤
          min 1 (2*eps/((∑ k, reference.mass (some k))-eps)) := by
  apply conditional_tv _ _ (paidMass_nonneg r H offers s hs)
    (fun k ↦ reference.nonnegative _) eps _ reserve
  change markedTV (fun k ↦ (firstPaidMass r H offers s hs).mass (some k))
    (fun k ↦ reference.mass (some k)) ≤ eps
  rw [markedTV_option _ _ (firstPaidMass r H offers s hs).total reference.total]
  exact he

/-- 18.11.35, L618. P/H: the complete marked comparison and positive acceptance reserve of PM1.11, on a common finite price interval. C: the actual accepted mean differs from the reference mean by at most interval width times the conditional TV allowance. This is a conditional price-law expectation, not an expectation of a random empirical histogram or a deterministic-reference identification of native means. -/
@[clause "18.11" 35]
theorem result_18_11_35_L618 (grid : Fin K → ℝ) (lo hi : ℝ) (hlh : lo ≤ hi)
    (hg : ∀ k, lo ≤ grid k ∧ grid k ≤ hi) :
    |priceMean (acceptedProbability (paidMass r H offers s hs)) grid-
      priceMean (acceptedProbability (fun k ↦ reference.mass (some k))) grid| ≤
        (hi-lo)*min 1 (2*eps/((∑ k, reference.mass (some k))-eps)) := by
  have h := result_18_11_34_L618 r H offers s hs reference eps he reserve
  have heps : 0 ≤ eps := (tv_nonneg _ _).trans he
  have hr : 0 < ∑ k, reference.mass (some k) := lt_of_le_of_lt heps reserve
  exact (expectation_range _ _ grid (accepted_normalization _ h.1)
    (accepted_normalization _ hr) lo hi hg).trans
      (mul_le_mul_of_nonneg_left h.2 (sub_nonneg.mpr hlh))

/-- 18.11.36, L618. P/H: the same complete native/reference mark comparison, reserve and bounded price interval. C: accepted variances differ by at most squared width times the conditional TV allowance, retaining both distributions' own means. The estimate applies to spread variance and does not turn a one-price reference into certain native concentration. -/
@[clause "18.11" 36]
theorem result_18_11_36_L618 (grid : Fin K → ℝ) (lo hi : ℝ) (hlh : lo ≤ hi)
    (hg : ∀ k, lo ≤ grid k ∧ grid k ≤ hi) :
    |priceVariance (acceptedProbability (paidMass r H offers s hs)) grid-
      priceVariance (acceptedProbability (fun k ↦ reference.mass (some k))) grid| ≤
        (hi-lo)^2*min 1 (2*eps/((∑ k, reference.mass (some k))-eps)) := by
  have h := result_18_11_34_L618 r H offers s hs reference eps he reserve
  have heps : 0 ≤ eps := (tv_nonneg _ _).trans he
  have hr : 0 < ∑ k, reference.mass (some k) := lt_of_le_of_lt heps reserve
  exact (variance_range _ _ grid
    (fun k ↦ div_nonneg (paidMass_nonneg r H offers s hs k) h.1.le)
    (fun k ↦ div_nonneg (reference.nonnegative _) hr.le)
    (accepted_normalization _ h.1) (accepted_normalization _ hr) lo hi hlh hg).trans
      (mul_le_mul_of_nonneg_left h.2 (sq_nonneg _))
end Reserve

end
end MindFormal.A617Market
