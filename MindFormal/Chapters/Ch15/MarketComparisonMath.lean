import MindFormal.Chapters.Ch15.MarketComparisonMath.Bands
import MindFormal.Chapters.Ch15.MarketComparisonMath.TwoPrice
import MindFormal.Tools.MarketComparisonMath.Welfare
import MindTag
set_option linter.style.header false

/-! L523: nine conditional market comparisons at their printed hypotheses.
The received-state/whole-domain laws and simultaneous response bands are
source premises. No acquired sibling witness or stationary existence is used.
-/

namespace MindFormal
noncomputable section
open Set MarketComparisonMath
open scoped BigOperators

/-- 18.24.1; L523. P: the source-admitted actual continuation/receipt family,
feasible initial and target cash, the complete unit-and-nonnegative-money
affordable domain, and W3.1's actual learned reads with positive money slopes.
E: one candidate price indexes both its financing transfers and the states
after those same receipts. Support requires both whole-budget maxima under
these post-experience reads, and implies the same-price cutoff comparisons,
the admissible interval and balanced forced transfers. The data do not assert
their native acquisition; no pre-transfer standard is substituted. U: none. -/
@[clause "18.24" 1]
theorem result_18_24_1_L523 {State : Fin 2 → Type*} (F : Redistribution State)
    (p t1 t2 : ℝ) (h : F.supports p t1 t2) :
    p ∈ F.admissible ∧ t1 = F.d - p ∧ t2 = p - F.d ∧ t1 + t2 = 0 ∧
      F.cutoff 0 p ≤ p ∧ p ≤ F.cutoff 1 p ∧
      BudgetMaximum (F.read 0 (F.receipt 0 p)) p (F.m1 + F.d) false (F.m1 + F.d) ∧
      BudgetMaximum (F.read 1 (F.receipt 1 p)) p (p + (F.m2 - F.d)) true (F.m2 - F.d) := by
  obtain ⟨hp,ht1,ht2,hb1,hb2⟩ := (redistribution_support_iff F p t1 t2).mp h
  exact ⟨hp,ht1,ht2,by linarith,hb1,hb2,h.2.2.1,h.2.2.2⟩

/-- 18.24.2; L523. P: the same given actual receipt/continuation family and
positive-slope whole-bundle order W3.1, on every affordable binary holding
and nonnegative cash balance, with feasible target cash. E: W3.2 is an iff:
admissibility, t1=d-p=-t2 and b1(p)≤p≤b2(p). The proof optimizes cash for
both holdings over the entire budget. Offsets and price-dependent money
slopes remain. Weak ties certify maximizing sets; actual tie execution needs
the separately declared native rule and transfer/trade route. U: none. -/
@[clause "18.24" 2]
theorem result_18_24_2_L523 {State : Fin 2 → Type*} (F : Redistribution State)
    (p t1 t2 : ℝ) :
    F.supports p t1 t2 ↔ p ∈ F.admissible ∧ t1 = F.d - p ∧ t2 = p - F.d ∧
      F.cutoff 0 p ≤ p ∧ p ≤ F.cutoff 1 p :=
  redistribution_support_iff F p t1 t2

/-- 18.24.3; L523. P: W3's given actual complete-domain family and uniform
W3.3 bands for both traders, with nonnegative errors. E: OuterConsequences
derives the undivided necessary inequalities for every coefficient sign;
only 1+chi_l>0 gives W3.4's divided outer interval intersected with the
admissible prices. An empty such interval excludes support throughout this
declared receipt/transfer family. Negative coefficients reverse inequalities;
zero coefficients give constant feasibility tests. On noisy families these
are pathwise conclusions on the simultaneous band event. U: none. -/
@[clause "18.24" 3]
theorem result_18_24_3_L523 {State : Fin 2 → Type*} (F : Redistribution State)
    (base chi err : Fin 2 → ℝ) (h : ResponseBands F base chi err) :
    OuterConsequences F base chi err := outer_consequences F base chi err h

/-- 18.24.4; L523. P: those same simultaneous uniform actual-response bands,
complete affordable domain and positive money slopes. E: InnerConsequences
proves sufficient undivided tests at all coefficient signs, and W3.4's
divided inner interval when 1+chi_l>0. Strict tests give strict cutoffs and
strict actual unit comparisons. Zero bands make the solved interval exact.
Both conclusions quantify the whole candidate family; pointwise confidence
after selection cannot supply this premise. Native affine slopes or an
executed redistribution are not constructed by this conditional test. U: none. -/
@[clause "18.24" 4]
theorem result_18_24_4_L523 {State : Fin 2 → Type*} (F : Redistribution State)
    (base chi err : Fin 2 → ℝ) (h : ResponseBands F base chi err) :
    InnerConsequences F base chi err := inner_consequences F base chi err h

/-- 18.24.5; L523. P: the source's specified closed interval of admissible
prices, continuous coupled actual responses on the whole interval (including
native branch changes), gap≥2Delta>0 and the two endpoint midpoint bounds.
E: IVT constructs a fixed midpoint price, its forced balanced financing,
both whole-budget maxima and both strict Delta cutoff margins, also proving
strict actual unit comparisons at its own post-experience states. For noisy
families the hypotheses must hold simultaneously on the coupled event.
This is existence under the given family, with no search or native-family
construction or actual execution assertion. U: none. -/
@[clause "18.24" 5]
theorem result_18_24_5_L523 {State : Fin 2 → Type*} (F : Redistribution State)
    (lo hi delta : ℝ) (hlohi : lo ≤ hi) (hsub : Icc lo hi ⊆ F.admissible)
    (hdelta : 0 < delta) (h1 : ContinuousOn (F.cutoff 0) (Icc lo hi))
    (h2 : ContinuousOn (F.cutoff 1) (Icc lo hi))
    (hgap : ∀ p ∈ Icc lo hi, 2 * delta ≤ F.cutoff 1 p - F.cutoff 0 p)
    (hlo : lo ≤ (F.cutoff 0 lo + F.cutoff 1 lo) / 2)
    (hhi : (F.cutoff 0 hi + F.cutoff 1 hi) / 2 ≤ hi) :
    ∃ p ∈ Icc lo hi, F.supports p (F.d - p) (p - F.d) ∧
      p = (F.cutoff 0 p + F.cutoff 1 p) / 2 ∧
      F.cutoff 0 p ≤ p - delta ∧ p + delta ≤ F.cutoff 1 p ∧
      F.cutoff 0 p < p ∧ p < F.cutoff 1 p ∧ F.strictUnitSupport p := by
  obtain ⟨p,hp,hs,hm,hl,hr,hsl,hsr⟩ :=
    continuous_support F lo hi delta hlohi hsub hdelta h1 h2 hgap hlo hhi
  exact ⟨p,hp,hs,hm,hl,hr,hsl,hsr,strict_unit_support F p (hsub hp) hsl hsr⟩

/-- 18.13.1; L523. P: finite traders and accounted resources, feasible
candidate and alternatives in their whole declared bundle domains, one fixed
complete transitive judging relation per trader, nonnegative nonzero prices,
and all weak/strict PM3.1 inequalities in that same standard. E: any Pareto
improvement has total cost strictly above endowment while feasibility gives
at most endowment cost, a contradiction. All consequences affecting this
comparison must be accounted for, or the claim is restricted to the declared
resources without external effects. Price records alone do not supply the
certificate, a welfare standard or its preservation during implementation.
Discrete domains may use this certificate directly. U: none. -/
@[clause "18.13" 1]
theorem result_18_13_1_L523 {Trader Good : Type*} [Fintype Trader] [Fintype Good]
    (D : Trader → Set (Good → ℝ)) (endowment : Trader → Good → ℝ)
    (p : ResourcePrices Good) (R : Trader → JudgingOrder (Good → ℝ))
    (candidate : ResourceAllocation D endowment)
    (h : PriceCertificate D endowment p R candidate) :
    ¬ ∃ alternative : ResourceAllocation D endowment,
      ParetoImprovement D endowment R candidate alternative :=
  price_excludes_pareto D endowment p R candidate h

/-- 18.13.6; L523. P: the same fixed complete transitive judging standards,
accounted finite resources, feasible allocation and nonnegative nonzero
prices. Each chosen bundle maximizes that same order on its ENTIRE budget
domain; local nonsatiation is relative to the declared bundle domain. E:
finite linear resource cost is continuous, so slack contains a relative
affordable neighborhood. Nonsatiation/transitivity derive the weak cost
bound, and budget maximization the strict bound. This derives PM3.1 and its
Pareto contradiction. Convexity, equilibrium existence and stationary
population construction are unnecessary. A finite sampled menu supplies
neither this full-domain premise nor nearby nonsatiation. U: none. -/
@[clause "18.13" 6]
theorem result_18_13_6_L523 {Trader Good : Type*} [Fintype Trader] [Fintype Good]
    (D : Trader → Set (Good → ℝ)) (endowment : Trader → Good → ℝ)
    (p : ResourcePrices Good) (R : Trader → JudgingOrder (Good → ℝ))
    (candidate : ResourceAllocation D endowment)
    (hmax : ∀ l, FullBudgetMaximum (R l) (D l) (resourceCost p)
      (resourceCost p (endowment l)) (candidate.bundle l))
    (hns : ∀ l, LocallyNonsatiated (R l) (D l)) :
    PriceCertificate D endowment p R candidate ∧
      ¬ ∃ alternative : ResourceAllocation D endowment,
        ParetoImprovement D endowment R candidate alternative := by
  have h := textbook_price_certificate D endowment p R candidate hmax hns
  exact ⟨h,price_excludes_pareto D endowment p R candidate h⟩

/-- 18.15.1; L523. P: PM1's represented finite accepted-price instrument for
one identical good, nonnegative accepted masses and positive total mass.
E: normalization, nonnegative centered variance, the exact IM2.1 double sum
and positivity iff two distinct prices have positive accepted mass. Zero
individual masses are allowed, and a single price on all positive mass has
variance zero even with other posted prices. Empty acceptance is excluded
by positive total mass. Persistence, stationary occupation and ergodicity
remain their separate source conditions; posted spread alone is insufficient.
No native acquisition or equilibrium claim is added. U: none. -/
@[clause "18.15" 1]
theorem result_18_15_1_L523 {K : Type*} [Fintype K] (mass price : K → ℝ)
    (hm : ∀ i, 0 ≤ mass i) (htotal : 0 < ∑ i, mass i) :
    FiniteVarianceConsequences mass price := finite_variance_consequences mass price hm htotal

/-- 18.15.7; L523. P: IM2.3's fixed feasible opportunities and unchanged
supply/comparison conditions, preserved noise-free strict cutoffs, seller
cutoff<1, buyer cutoffs 2/4, equal price opportunities at 1/3, and uniform
buyer sampling with high-type fraction theta in [0,1]. E: TwoPriceConsequences
derives masses 1/2 and theta/2 from those sampled strict comparisons, both
probabilities, mean 1+2theta/(1+theta), variance 4theta/(1+theta)^2 and
derivative 4(1-theta)/(1+theta)^3. At theta=0 only the low price is accepted;
at theta=1 identical cutoffs accept both prices with variance 1. The
derivative uses the explicit algebraic extension, so also supplies the
one-sided endpoint derivatives on [0,1]. This conditional held reference
does not assert native acquisition, a noisy law or infinite-time persistence.
U: none. -/
@[clause "18.15" 7]
theorem result_18_15_7_L523 (feasible : Bool → Bool → Prop) [DecidableRel feasible]
    (hfeasible : ∀ price buyer, feasible price buyer) (seller theta : ℝ)
    (hs : seller < 1) (htheta : theta ∈ Icc (0 : ℝ) 1) :
    TwoPriceConsequences feasible seller theta :=
  two_price_consequences feasible hfeasible seller hs theta htheta

end
end MindFormal
