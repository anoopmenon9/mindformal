import MindTag
import MindFormal.Run.A617Market.AuctionRows
import MindFormal.Run.A617Market.SecondMoments
import MindFormal.Tools.A617Market.AuctionPracticeRead
import MindFormal.Tools.A617Market.AuctionTwoQuote
import MindFormal.Tools.A617Market.AuctionTraining
import MindFormal.Run.A617Market.AuctionTransfer

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.A617Market
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A595Trade
open MarketComparisonMath MarketResponseCalculus Auction
open CountableScopeRepair.CompleteProjection
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

/-- 18.14.1, L618. P: the public-book native encounter family, retaining
all submissions, off-turn acts, reservations, cancellations, arrival order,
resting assents, paid prices and causal profit/no-sale returns. Counts are
computed by this book from complete native histories, including every
price and future occupancy change. H: matched schedules/competitive benchmark,
positive accepted count, differentiability, and the two printed concentrating
covariance signs for the complete selected response; zero masses have zero
derivative for this logarithmic display. C: IM1.1 gives precisely those
negative derivatives of benchmark squared loss and price variance. This is
a conditional local effect beyond the matched institution, not an invariant
existence or an unconditional beneficial-reward assertion. -/
@[clause "18.14" 1]
theorem result_18_14_1_L618 {Ω J K : Type*} [mΩ : MeasurableSpace Ω] [Fintype K]
    {N : ℕ} {M n : Fin N → ℕ} {V Λ : Fin N → Type*}
    [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
    {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    (r : ℝ → ObservedContinuation μ ℱ (Fin N) M n V Λ J) (H : ℝ≥0)
    (price : K → ℝ) (meaning : (a : Fin N) → Fin (M a) → Message K)
    (initial : ℝ → Ω → Book (Fin N) K) (dot : K → ℝ) (x benchmark : ℝ)
    (finiteCounts : ∀ y k,Integrable (fun ω ↦ priceCount k
      (fullSnapshot price meaning (initial y ω) (nativeHistories (r y) H ω))) μ)
    (hd : ∀ k,HasDerivAt (fun y ↦ nativeCounts (r y) H price meaning (initial y) k) (dot k) x)
    (ha : 0<∑ k,nativeCounts (r x) H price meaning (initial x) k)
    (hz : ∀ k,nativeCounts (r x) H price meaning (initial x) k=0 → dot k=0)
    (hmean : covariance (acceptedProbability (nativeCounts (r x) H price meaning (initial x)))
      (fun k ↦ (price k-benchmark)^2)
      (elasticity (fun y ↦ nativeCounts (r y) H price meaning (initial y)) dot x)<0)
    (hvar : covariance (acceptedProbability (nativeCounts (r x) H price meaning (initial x)))
      (fun k ↦ (price k-priceMean
        (acceptedProbability (nativeCounts (r x) H price meaning (initial x))) price)^2)
      (elasticity (fun y ↦ nativeCounts (r y) H price meaning (initial y)) dot x)<0) :
    (∀ k,0≤nativeCounts (r x) H price meaning (initial x) k) ∧
    ∃ dm dv : ℝ,dm<0 ∧ dv<0 ∧
      HasDerivAt (fun y ↦ priceMean (acceptedProbability
        (nativeCounts (r y) H price meaning (initial y))) (fun k ↦ (price k-benchmark)^2)) dm x ∧
      HasDerivAt (fun y ↦ priceVariance (acceptedProbability
        (nativeCounts (r y) H price meaning (initial y))) price) dv x := by
  obtain ⟨hm,hv⟩ := concentrating_response
    (fun y ↦ nativeCounts (r y) H price meaning (initial y)) dot price x benchmark hd ha hz
  refine ⟨?_,⟨_,_,hmean,hvar,hm,hv⟩⟩
  intro k
  change 0≤∫ ω,priceCount k
    (fullSnapshot price meaning (initial x ω) (nativeHistories (r x) H ω)) ∂μ
  have h := integral_mono (integrable_zero Ω ℝ μ) (finiteCounts x k)
    (fun ω ↦ Nat.cast_nonneg (α:=ℝ) _)
  simpa only [Pi.zero_apply,integral_zero] using h

/-- 18.14.2, L618. P: the printed zero-start scalar averaged preparation
and fixed postpractice Gaussian sign query; the actual executable public
book is identical for learned and external random quoting. H: independent
Gaussian blank innovations, positive retention/noise, positive conversion
and experienced return contrast, matched opportunities, qualified sign read
and no third counted execution (native use is through AuctionEnclosure's
complete slot/queue certificate). C: the recurrence, finite Gaussian CDF,
and IM1.3 imply strictly smaller absolute mean distance from the designated
low benchmark. No initial comparison bank or native Gaussian mean is supplied;
practice is the explicit accumulated zero-start response, not an independent
behavioral update axiom. Random quoting is an external program control. -/
@[clause "18.14" 2]
theorem result_18_14_2_L618 {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {low high cost theta cv e : ℝ} (hl : 0≤low) (hh : low<high)
    (ht : 0<theta) (ht1 : theta≤1) (hcv : 0<cv)
    (contrast : theta*(high-cost)<low-cost) (he : 0<e) (he1 : e<1)
    {v : ℝ≥0} (hv : 0 < v) (Z : ℕ → Ω → ℝ) (hi : iIndepFun Z μ)
    (hZ : ∀ j,HasLaw (Z j) (gaussianReal 0 v) μ) {m : ℕ} (hm : 0 < m) :
    AveragedPractice cv e (fun i ↦ if i=0 then low-cost else theta*(high-cost)) Z ∧
    |priceMean (acceptedProbability (twoQuoteMass low high
      (μ.real {ω | 0<practice e (cv*((low-cost)-theta*(high-cost))) Z m ω}) theta))
        (twoPrice low high)-low|<
      |priceMean (acceptedProbability (twoQuoteMass low high (1/2) theta))
        (twoPrice low high)-low| := by
  obtain ⟨_,hp,hp1⟩ := practice_prefers_low he he1
    (mul_pos hcv (sub_pos.mpr contrast)) hv Z hi hZ hm
  refine ⟨averagedPractice_exists hcv he he1 _ Z,?_⟩
  exact (twoQuote_improvement hl hh ht ht1 hp hp1).1

/-- 18.14.3, L618. P/H: precisely the same finite averaged-training,
matched-book and qualified-sign corner as 18.14.2. C: the accepted variance
is Delta² h_m(1-h_m), and is strictly below the external constrained random
quote control Delta² h_ZI(1-h_ZI). Complete native queue/strip/stream errors
are transferred by the common mark coupling and PM1.11 reserve; no repeated
infinite-time interpretation is obtained from a finite certificate. -/
@[clause "18.14" 3]
theorem result_18_14_3_L618 {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {low high cost theta cv e : ℝ} (hl : 0≤low) (hh : low<high)
    (ht : 0<theta) (ht1 : theta≤1) (hcv : 0<cv)
    (contrast : theta*(high-cost)<low-cost) (he : 0<e) (he1 : e<1)
    {v : ℝ≥0} (hv : 0 < v) (Z : ℕ → Ω → ℝ) (hi : iIndepFun Z μ)
    (hZ : ∀ j,HasLaw (Z j) (gaussianReal 0 v) μ) {m : ℕ} (hm : 0 < m) :
    AveragedPractice cv e (fun i ↦ if i=0 then low-cost else theta*(high-cost)) Z ∧
    priceVariance (acceptedProbability (twoQuoteMass low high
      (μ.real {ω | 0<practice e (cv*((low-cost)-theta*(high-cost))) Z m ω}) theta))
        (twoPrice low high)<
      priceVariance (acceptedProbability (twoQuoteMass low high (1/2) theta))
        (twoPrice low high) := by
  obtain ⟨_,hp,hp1⟩ := practice_prefers_low he he1
    (mul_pos hcv (sub_pos.mpr contrast)) hv Z hi hZ hm
  refine ⟨averagedPractice_exists hcv he he1 _ Z,?_⟩
  exact (twoQuote_improvement hl hh ht ht1 hp hp1).2

/-- 18.14.4, L618. P: the same buyer, seller and unit in either actual
filled two-quote branch, with both bids capped by the buyer's assigned value
and the low ask above cost. C: both learner and constrained random program
obtain exactly buyer value minus seller cost on every completed trade,
nonnegative under these caps. Equality is per completed trade, not a claim
of equal fill probability, maximal aggregate surplus or a silent removal
of the program's budget/inventory constraints. -/
@[clause "18.14" 4]
theorem result_18_14_4_L618 {low high cost buyerValue : ℝ}
    (hl : 0≤low) (hh : low<high) (hc : cost≤low) (hb : high≤buyerValue)
    (learnedAsk programAsk learnedBid programBid paidLearned paidProgram : Bool)
    (hL : twoQuoteTrial low high learnedAsk learnedBid=some paidLearned)
    (hP : twoQuoteTrial low high programAsk programBid=some paidProgram) :
    (buyerValue-twoPrice low high paidLearned)+(twoPrice low high paidLearned-cost)=
      (buyerValue-twoPrice low high paidProgram)+(twoPrice low high paidProgram-cost) ∧
    (buyerValue-twoPrice low high paidLearned)+(twoPrice low high paidLearned-cost)=
      buyerValue-cost ∧ 0≤buyerValue-cost ∧
    twoQuoteTrial low high learnedAsk learnedBid=
      (if learnedAsk then some false else if learnedBid then some true else none) ∧
    paidLearned = !learnedAsk ∧ paidProgram = !programAsk := by
  rw [same_surplus,same_surplus]
  refine ⟨rfl,rfl,sub_nonneg.mpr (hc.trans (hh.le.trans hb)),
    twoQuoteTrial_eq hl hh _ _,?_,?_⟩
  · rw [twoQuoteTrial_eq hl hh] at hL
    cases learnedAsk <;> cases learnedBid <;> simpa using hL.symm
  · rw [twoQuoteTrial_eq hl hh] at hP
    cases programAsk <;> cases programBid <;> simpa using hP.symm

/-- 18.14.5, L618, corrected actual-innovation form. P: the general
complete native auction encounter, its augmented book/ledger/clock/history
world and full admitted I--V dynamics. H: the printed invariant endpoint
law and L1 moments of each complete coordinate. C: every coordinate obeys
its complete writer/floor-push
occupation balance, retaining its actual original innovation mean (A611).
Thus no held gain, scalar-kind, quiet focus or pair-sweep hypothesis is
introduced. The signed second-moment version is also provided whenever the
printed square/unstopping holds justify its original innovation centering.
No invariant law or positive stationary flow in a depleting period is inferred. -/
@[clause "18.14" 5]
theorem result_18_14_5_L618 {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Finite J]
    {N : ℕ} {M n : Fin N → ℕ} {V Λ : Fin N → Type*}
    [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
    {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
    (E : CompleteExperiment (A:=Fin N) (N:=M) (n:=n) (V:=V) (Λ:=Λ) hB)
    (τ : Ω → ℝ≥0)
    (stationary : ∀ a c,StationaryCoordinate E τ a c) :
    (∀ a c,occupation (μ:=μ) τ (fun t ω ↦ writer E a t ω c)+pushRate E τ a c+
      innovationRate E τ a c=0) ∧
    (∀ (_hnull : ∀ U : Set Ω,μ U=0 → MeasurableSet[ℱ 0] U) a c
      (_sq : QuadraticUnstopping E τ a c),
      IdentDistrib (fun ω ↦ E.observed.path a (τ ω) ω c) (fun ω ↦ E.observed.path a 0 ω c) μ μ →
      occupation (μ:=μ) τ (fun t ω ↦ 2*E.observed.path a t ω c*writer E a t ω c)+
        occupation (μ:=μ) τ (originalQV E a c)=0) := by
  refine ⟨fun a c ↦ ?_,fun hnull a c sq hlaw ↦ quadratic_occupation E hnull τ a c sq hlaw⟩
  exact occupation_balance E τ a c (stationary a c).initial (stationary a c).drift
    (stationary a c).push (stationary a c).innovation (stationary a c).law

end
end MindFormal.A617Market
