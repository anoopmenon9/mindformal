import MindFormal.Chapters.Ch12.A652JudgmentBalance.Stationary
import MindTag

set_option linter.style.header false

namespace MindFormal.A664PlanningBalance
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld A652JudgmentBalance
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- 15.14.16; ORDER L665, planning's stationary II/III/activity balance.
P: E is the given complete admitted augmented experiment, on its finitely
many original Brownian sources. Its full normalization pool, both II writers,
moving gain, every III kind/rate/horizon and assembled planning residual, D4,
actual IV/V clocks, unfinished pulses and releases, every output rival and
strict-past actual-act return remain those of E. NativeBoundaries imposes
exactly the physical zero activity floor, with no upper activity boundary
and signed unbounded relations and values.
H: the existing integrable stationary augmented regime supplies H, the
initial coordinate, joint full-writer and physical regulator first moments,
equal endpoint laws and stationary actual-writer laws on the arbitrary
positive finite horizon t. The positive horizon is part of StationaryMoments.
The J7 citation in 15.14 carries J7's approved UI hold at every finite horizon;
passage is its coordinatewise specialization to this same E, a and t.
NoisyPassages uses UnifIntegrable ... 1 for the actual cumulative stopped
innovations, not deterministic-time marginal UI. The original localization
clocks are common to all coordinates/minds: CompleteProjection.window.time
uses the same equation window, cumulative joins take maxima, and eventual
horizon coverage is proved. stoppedInnovation_native identifies these rows
with the actual original innovation at their stopped times. L653 proves
zero stopped means, convergence, the UI/L1 passage and centering from these
holds; neither centering nor a desired drift/balance is an input. D4's zero
loading follows from admission. Supplied proof steps: none.
C: every full II writer has zero mean, retaining both writers, all support
and normalized-pool products and the moving gain inside the expectation.
For every III kind, horizon and value coordinate the expected full writer
presence * eta * response(assembledResidual) is zero, with unequal rates
retained. Activity obeys nu * (E[target] - E[activity]) + mean reflection
rate = 0. That rate is the actual expected lower-regulator increment divided
by t, is nonnegative, and its regulator is constant on every interval of
strictly positive activity. D4's positive-rate trace and activity means
agree. These are necessary balances in the supplied stationary regime;
existence, attraction, independence or pathwise constancy is not inferred.
The proof reuses the installed whole L653 theorem at its actual signature.
L657's signed-tail diagnostics add no hypothesis to this specialization. -/
@[clause "15.14" 16]
theorem result_15_14_16_L665
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (boundary : A648CenteredOccupation.NativeBoundaries E)
    (a : A) (t : ℝ≥0) (H : ∀ c, A617Judgment.StationaryMoments E a t c)
    (passage : NoisyPassages E a t) :
    (∀ i j, (∫ ω, relationWriter E a i j 0 ω ∂μ) = 0) ∧
    (∀ i k v, (∫ ω,
      (E.observed.member a).drift.presence (mindTrace (E.observed.path a 0 ω) i) *
        (E.observed.member a).drift.η k * (E.observed.member a).drift.response
          (assembledResidual (E.observed.member a).drift (E.observed.input 0 ω a)
            (E.observed.path a 0 ω) v) k ∂μ) = 0) ∧
    (∀ i, 0 ≤ reflectionRate E a t i ∧
      (E.observed.member a).drift.activity.ν *
        ((∫ ω, A617Market.activityTarget E a i 0 ω ∂μ) -
          (∫ ω, mindActivity (E.observed.path a 0 ω) i ∂μ)) + reflectionRate E a t i = 0 ∧
      (∀ᵐ ω ∂μ, ∀ s u, s ≤ u →
        (∀ v ∈ Icc s u, 0 < mindActivity (E.observed.path a v ω) i) →
        E.normal.lower a s ω (.inr (.inl i)) = E.normal.lower a u ω (.inr (.inl i)))) ∧
    (∀ i l, 0 < (E.observed.member a).rate l ∧
      (∫ ω, mindTrace (E.observed.path a 0 ω) i l ∂μ) =
        ∫ ω, mindActivity (E.observed.path a 0 ω) i ∂μ) := by
  exact A652JudgmentBalance.result_15_9_20_L653 E boundary a t H passage

end
end MindFormal.A664PlanningBalance
