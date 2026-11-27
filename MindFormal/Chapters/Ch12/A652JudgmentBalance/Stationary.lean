import MindFormal.Run.A652JudgmentBalance.Stationary
import MindTag

set_option linter.style.header false

namespace MindFormal.A652JudgmentBalance
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- 15.9.20; ORDER L653, the centered J7 stationary conclusion.
P: E is the given complete admitted experiment on its finitely many original
Brownian sources. Its actual entering state, full normalization pool, moving
gain, every III kind/horizon, D4, native IV/V clocks and unfinished pulses,
output rivals and strict-past actual-act returns are retained. The boundary
family is exactly the physical zero activity floor with signed unbounded W/v.
H: H gives the printed stationary first state, joint full-writer and physical
regulator moments, endpoint laws and stationary writer laws. J7 says "with
the required finite moments", not PM1's stopped-expectation sentence. The
necessary stochastic first-moment passage is unpacked explicitly as passage:
uniform integrability of the cumulative original stopped coordinate
innovations at this same finite horizon. These are genuine predictable joins
of E's original rows, not surrogate noise. Their zero expectations and
eventual pathwise agreement with the actual innovation are proved; Vitali
then proves L1 and expectation passage. Ordinary L1 moments, localization and
stationarity alone are never claimed to supply it. No blanket second moments
or desired zero mean/balance is supplied. D4 needs no passage hypothesis,
because its zero loading is derived from admission. Supplied proof steps: none.
C: every complete II row has E[M{C((1-beta)e+beta x)-
((1-beta)C x^T+beta x I)w}]=0 (relationWriter's proved entrywise form), with
all correlated products and the actual gain inside the expectation; every
III kind/horizon has E[C_i eta_b k_b(delta(tau))]=0 with the full forecast and
presence derivative in assembledResidual. Activity obeys nu(ET_i-Ex_i)+
ell_i_refl=0, with the actual lower-regulator rate nonnegative and its support
at zero proved below. At each own positive D4 rate, trace and activity means
agree. The conclusion is itself centered. No stationary law, convergence,
independence, frozen gain or constant sample path is constructed or inferred. -/
@[clause "15.9" 20]
theorem result_15_9_20_L653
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
  refine ⟨fun i j ↦ relation_balance E boundary a t i j (H _) (passage.relation i j),
    fun i k v ↦ value_balance E boundary a t i k v (H _) (passage.value i k v),
    fun i ↦ ⟨reflectionRate_nonnegative E a t i,
      activity_balance E boundary a t i (H _) (passage.activity i),
      activity_reflection_support E boundary a i⟩,
    fun i l ↦ ⟨(E.admitted a).rate_positive l, trace_balance E a t i l (H _) (H _)⟩⟩

end
end MindFormal.A652JudgmentBalance
