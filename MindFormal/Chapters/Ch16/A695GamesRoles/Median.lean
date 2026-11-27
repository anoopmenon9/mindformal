import MindTag
import MindFormal.Run.A695GamesRoles.Median
import MindFormal.Run.A695GamesRoles.MedianMargins

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A695GamesRoles
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A674GeneralNoise A678NativeEncounter
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- 19.18.1, IG1.1, L697. The full native round records compute the
joint submission laws. Freedom AND completion remain in the denominator.
Subtraction telescopes all three actual increments, so their summed sign
at every numerical cutoff is exactly the first/fourth lower-tail ordering.
The measurable numerical median read is a statistic of those complete
records; the identity holds for every such statistic and arbitrary coupled
players. No pathwise, every-player, every-round or asymptotic-zero order
is concluded from this distributional signed condition. -/
@[clause "19.18" 1]
theorem result_19_18_1_L697 (floor : FloorOnly E) {Pending History Mark : Type*}
    [MeasurableSpace Pending] [MeasurableSpace History]
    [MeasurableSpace Mark] [StandardBorelSpace Mark] [Nonempty Mark]
    (D : ℕ → RoundInstrument (Ω := Ω) (Pending := Pending) (History := History) (Mark := Mark))
    (complete : ℕ → Set (OfferRecord A N n V Λ Mark))
    (median : ℕ → OfferRecord A N n V Λ Mark → ℝ)
    (hfree : ∀ j, MeasurableSet (complete j)) (hmedian : ∀ j, Measurable (median j))
    (positive : ∀ j ≤ 3, 0 < roundDenominator E D complete j) :
    (∀ j, (D j).kernel E ∘ₘ μ.map ((D j).enter E) = μ.map ((D j).record E)) ∧
    (∀ j cut, MeasurableSet {r | median j r ≤ cut}) ∧
    ∀ cut : ℝ,
      ((cond (μ.map ((D 0).record E)) (complete 0)).real {r | median 0 r ≤ cut} ≤
        (cond (μ.map ((D 3).record E)) (complete 3)).real {r | median 3 r ≤ cut} ↔
      0 ≤ tailIncrement (roundNumerator E D complete median cut)
          (roundDenominator E D complete) 0 +
        tailIncrement (roundNumerator E D complete median cut)
          (roundDenominator E D complete) 1 +
        tailIncrement (roundNumerator E D complete median cut)
          (roundDenominator E D complete) 2) :=
  native_lower_tail E floor D complete median hfree hmedian positive

/-- 19.18.2, L697. The complete original-ground finite certificate
derives the history error before applying the strict first/fourth median
margins. Completed-round CDFs pay both denominator errors. The same-group
decrease event pays the one whole-history error and needs no temporal
independence. Distributional medians and an observed within-group decrease
remain separate conclusions, with a majority only under its strict bill. -/
@[clause "19.18" 2]
theorem result_19_18_2_L697 [Finite J] (floor : FloorOnly E) {H : ℝ≥0}
    (D : FiniteComparison E H) : MedianMargins D := finite_median_margins D floor

end
end MindFormal.A695GamesRoles
