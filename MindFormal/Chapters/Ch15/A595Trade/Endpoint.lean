import MindTag
import MindFormal.Run.A595Trade.Contracts
import MindFormal.Tools.A595Trade.OfferBudget
import MindFormal.Run.A595Trade.Construction
set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A595Trade
/-- 18.12.5, L596. P: the actual finite native bilateral settlement route
on arbitrary original-source complete histories, with K conserved units,
represented pair/grid opportunities and individual decision slots. H:
strict reference comparisons, affordability and complete affordable offered
pairs survive outside one whole-continuation failure event; each remaining
actual assent race has its stated conditional error on every still-certified
incoming past, including every rival, release, earlier event, write and
pulse-expiry effect. C: PM2.5 bounds actual finite endpoint failure by
εsurv+Σεj, with no independence and the first error charged once. In the
single offered learned interior-price corner the same joint good event
also gives Q* gross trades, repeated paid price and each cash change.
The statement includes PM2.4's full C² read formula: the complete I–III/D4
drift, signed normal push as Stieltjes FV, original correlated stochastic
row and Hessian covariance term; literal event/ledger increments telescope
separately. Adverse FV plus excursion below the initial margin gives the
two-sided row price plus box failure, with zero bracket handled exactly.
Only Lipschitz reads use the full-state tube margin instead. The complete
same-domain finite enclosure is included, with both II writers, vector III,
gain, traces, pulse and returned-input mismatch paid. Actual public slots
give N(N−1)|grid|K(N−K) offers and 2J decisions, or N(N−1)Q* in the common
price corner. Countability is used only inside the native C² calculus;
GIVEN-history endpoint interfaces remain unrestricted in original J. -/
@[clause "18.12" 5]
theorem result_18_12_5_L596 :
    NativeEndpointLaw ∧ CommonEndpointLaw ∧ CompleteReadLaw ∧ ComparisonSurvivalLaw ∧
      EventReadLaw ∧ LipschitzReadLaw ∧ FiniteEnclosureLaw ∧
      (∀ N K G : ℕ, Fintype.card (OfferIndex N G (K * (N - K))) =
        N * (N - 1) * G * K * (N - K)) ∧
      (∀ N Q : ℕ, Fintype.card (OfferIndex N 1 Q) = N * (N - 1) * Q) ∧
      (∀ {N G T D : ℕ}, ∀ slot : Fin D → OfferIndex N G T × Fin 2,
        Function.Injective slot → D ≤ 2 * (N * (N - 1) * G * T)) :=
  ⟨@NativeEndpointLaw_proved, @CommonEndpointLaw_proved, @CompleteReadLaw_proved,
    @ComparisonSurvivalLaw_proved, @EventReadLaw_proved, @LipschitzReadLaw_proved,
    @FiniteEnclosureLaw_proved, sweep_offer_budget, common_offer_budget, decision_budget⟩
end MindFormal.A595Trade
