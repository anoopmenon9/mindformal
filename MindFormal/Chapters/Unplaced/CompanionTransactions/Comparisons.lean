import MindFormal.Tools.CompanionTransactions.MarketMath
import MindFormal.Tools.CompanionBounds.KilledSurvival
import MindFormal.Chapters.Unplaced.CompanionBounds.Histories
import MindTag

set_option linter.style.header false

namespace MindFormal.CompanionTransactions
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators
attribute [local instance] Classical.propDecidable

/-- 17.5.1. The printed comparison SUPPLIES the nonlinear acceptance
function and episode-level price randomization. The fair lottery on 0 and
2 and the sure price one have equal actual expectations. No acquisition
of this acceptance function by a native mind is asserted or assumed. -/
@[clause "17.5" 1]
theorem result_17_5_1 :
    (∫ b, lotteryPrice b ∂fairPriceCoin) =
      ∫ _ : Bool, (1 : ℝ) ∂fairPriceCoin := by
  rw [lottery_mean]
  rw [fairPrice_integral]
  norm_num

/-- 17.5.2. At the specified strict nonlinear cutoff the sure price is
refused. This is exactly the supplied acceptance-distribution comparison. -/
@[clause "17.5" 2]
theorem result_17_5_2 : lotteryAcceptance 1 = 0 := lottery_acceptance.1

/-- 17.5.3. Averaging the specified conditional acceptance probabilities
over the actual fair price draw gives one half; the equivalent acceptance
event also has probability one half on that probability space. -/
@[clause "17.5" 3]
theorem result_17_5_3 :
    (∫ b, lotteryAcceptance (lotteryPrice b) ∂fairPriceCoin) = 1 / 2 ∧
      fairPriceCoin.real {b | lotteryAcceptance (lotteryPrice b) = 1} = 1 / 2 :=
  lottery_acceptance.2

/-- 18.1.1. For the supplied resource vector and declared strict
improvement relation, the SAME accounting functional is nonpositive on
feasible changes and strictly positive on every improvement. Consequently
there is no feasible strict improvement. No behavioral welfare premise
or necessity of the price certificate is added. -/
@[clause "18.1" 1]
theorem result_18_1_1 {Goods : Type*} [Fintype Goods] (p : Goods → ℝ)
    (feasible improvement : Set (Goods → ℝ))
    (resources : ∀ dc ∈ feasible, (∑ i, p i * dc i) ≤ 0)
    (strict : ∀ dc ∈ improvement, 0 < ∑ i, p i * dc i) :
    ¬ ∃ dc, dc ∈ feasible ∧ dc ∈ improvement := by
  rintro ⟨dc, hf, hi⟩
  exact Set.disjoint_left.mp
    (no_feasible_improvement (fun dc ↦ ∑ i, p i * dc i)
      feasible improvement resources strict) hf hi

/-- 18.2.1. The member type retains each mind/world and the marked law
retains the instrument's sampling and allowed protocols. A quantity
recovered from those complete distributions must be constant on their
fibers. This necessary condition assumes neither global measurable
descent nor an effective or measurable converse recovery theorem. -/
@[clause "18.2" 1]
theorem result_18_2_1 {M P R V : Type*} [MeasurableSpace R]
    (law : P → M → Measure R) (allowed : Set P) (quantity : M → V)
    (recover : (P → Measure R) → V)
    (identifies : ∀ x, recover (fun p ↦ if p ∈ allowed then law p x else 0) = quantity x)
    (x y : M) (same : ∀ p ∈ allowed, law p x = law p y) :
    quantity x = quantity y :=
  identified_constant_on_fibers law allowed quantity recover identifies x y same

/-- 18.4.2. S is the supplied complete history state, including clocks
and all dependencies of the specified tube. Finite discrete survival from
a safe entering history is exactly Q^n1, Qf=1_B P(1_B f). Continuous
survival is the safe-path probability and hence the mass of the endpoint
kernel killed at the first exit. No physical-state Markov closure or
independence between observations is inferred. -/
@[clause "18.4" 2]
theorem result_18_4_2 {S : Type*} [MeasurableSpace S]
    (P : Kernel S S) [IsMarkovKernel P] {B : Set S} (hB : MeasurableSet B)
    (n : ℕ) (x : S) (hx : x ∈ B)
    (paths : Kernel S (ℝ≥0 → S)) (t : ℝ≥0)
    (hsafe : MeasurableSet (CompanionBounds.safePath B t)) :
    Kernel.partialTraj (X := fun _ ↦ S) (chainKernel P) 0 n (fun _ ↦ x)
        {z | ∀ i, z i ∈ B} = (CompanionBounds.storageStep P B)^[n] 1 x ∧
      CompanionBounds.killedTransition paths B t hsafe x univ =
        paths x {z | ∀ u ≤ t, z u ∈ B} :=
  ⟨CompanionBounds.result_05_1_2 P hB n x hx,
    CompanionBounds.killed_survival paths B t hsafe x⟩

end
end MindFormal.CompanionTransactions
