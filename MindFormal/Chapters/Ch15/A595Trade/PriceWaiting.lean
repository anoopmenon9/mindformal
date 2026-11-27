import MindTag
import MindFormal.Run.A595Trade.Contracts
import MindFormal.Tools.A595Trade.PriceLaw
set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A595Trade
/-- 18.32.8, L596. P: the actual native legal settlement continuation,
learned positive-scale quasilinear whole-bundle tests and a single actually
offered interior price, under the separately asserted affordable full-budget
domain wherever continuum demand is claimed in 18.32.7. H: every actual
accepted comparison preserves its strict bundle sign; these signs imply
direct transfers from excess lower holders to missing top holders. The
waiting arms require full-past conditional opportunity lower bounds and
the stated finite or whole-run certificate. C: the budget in TR2.2 and the
constant-chance expected waiting bound is Q*, replacing the larger rank
deficit: unfinished probability ≤min(1,tail below Q* plus ε) and mean wait
≤Q*/p. The actual drop event is proved equivalent to native holdings
progress on certified prefixes. On completion gross count is exactly Q*,
the paid record repeats the single offered price, and each cash change
equals price times initial-minus-target holding. The learned finite complete
sweep arm derives that endpoint within Q* sweeps; Q*=0 has empty record and
zero wait. A finite menu alone supports only tested comparisons, and finite
survival protection gives no free infinite-time conclusion. Original J is
arbitrary throughout these given-history interfaces. -/
@[clause "18.32" 8]
theorem result_18_32_8_L596 :
    LearnedPriceLaw ∧ PriceFiniteLaw ∧ PriceExpectedLaw ∧ PriceAccountingLaw ∧ PriceSparseLaw ∧
      (∀ {Q : ℕ}, 0 < Q → ∀ price : ℝ,
        empiricalPrice (List.replicate Q price) = MeasureTheory.Measure.dirac price) :=
  ⟨@LearnedPriceLaw_proved, @PriceFiniteLaw_proved, @PriceExpectedLaw_proved,
    @PriceAccountingLaw_proved, @PriceSparseLaw_proved, @empiricalPrice_replicate⟩
end MindFormal.A595Trade
