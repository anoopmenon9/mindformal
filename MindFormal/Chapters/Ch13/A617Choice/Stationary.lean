import MindFormal.Run.A617Choice.Stationary
import MindTag

set_option linter.style.header false

namespace MindFormal.A617Choice
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld A652JudgmentBalance
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- 16.17.21; ORDER L621, full centered PT1 stationary identities.
E is the existing complete admitted experiment, with its finitely many
original Brownian sources, all moving writers, native clocks, pulses and
strict-past actual returns. H gives the printed stationary first state,
full-writer, regulator and joint time moments and stationary writer laws.
The physical boundary is zero-floor activity and signed unbounded W/v.
The source's additional true-martingale hold is imposed on the actual
original innovations at every finite horizon for each noisy coordinate.
Their initial values and expectations are proved zero from the original
window identity and martingale integral equality. No UI, invariant-law
existence, convergence, independence, desired mean or writer equality is
assumed. C: every complete gain-weighted II row and every nonlinear III
kind/horizon has zero mean write; D4 trace and activity means agree at each
own positive rate; nu(ET-Ex)+ell=0 with the actual nonnegative lower
reflection rate supported at zero. Products and moving gains remain inside
the integrals. D4 needs no stochastic centering premise. No supplied steps. -/
@[clause "16.17" 21]
theorem result_16_17_21_L621
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (boundary : A648CenteredOccupation.NativeBoundaries E)
    (a : A) (t : ℝ≥0) (H : ∀ c, A617Judgment.StationaryMoments E a t c)
    (martingale :
      (∀ i j, OriginalMartingale E a (.inl (i, j))) ∧
      (∀ i, OriginalMartingale E a (.inr (.inl i))) ∧
      (∀ i k v, OriginalMartingale E a (.inr (.inr (.inl (i, k, v)))))) :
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
  refine ⟨fun i j ↦ A617Choice.relation_balance E boundary a t i j (H _) (martingale.1 i j),
    fun i k v ↦ A617Choice.value_balance E boundary a t i k v (H _) (martingale.2.2 i k v),
    fun i ↦ ⟨reflectionRate_nonnegative E a t i,
      A617Choice.activity_balance E boundary a t i (H _) (martingale.2.1 i),
      activity_reflection_support E boundary a i⟩,
    fun i l ↦ ⟨(E.admitted a).rate_positive l, trace_balance E a t i l (H _) (H _)⟩⟩

end
end MindFormal.A617Choice
