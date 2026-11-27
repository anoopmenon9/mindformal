import MindTag
import MindFormal.Run.A648CenteredOccupation.CoordinateHolds
import MindFormal.Chapters.Ch15.A648CenteredOccupation.Moments
import MindFormal.Chapters.Ch15.A617Market.SecondMoments

set_option linter.style.header false

namespace MindFormal.A648CenteredOccupation
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration A617Market
open CountableScopeRepair.CompleteProjection
open scoped NNReal BigOperators

/-- 18.14.5; ORDER L649. P: the general complete native auction encounter on
its original finite-source Brownian ground, including the actual augmented book,
ledger, cancellations, outstanding assents, both clocks, unfinished pulse/history
and causal physical returns. H: the printed invariant endpoint laws, coordinate
first moments, finite positive mean duration and native physical boundaries;
FirstMomentPassages is PM1 §2's stopped-expectation passage for this same actual
experiment and duration. D4's original innovation is derived zero from admission,
so no additional trace passage hold is required. Each displayed specialization
retains its own printed occupation moments; the signed W/v square conclusions
retain their separate QuadraticUnstopping holds and original QV.
Supplied proof steps: none. C: every coordinate's complete writer occupation plus
actual physical push rate is zero. The activity/floor, D4, full two-writer relation
row, every entrywise covariance, nonlinear III and both signed square/QV balances
follow explicitly below. Gain, all value kinds/horizons and unequal rates remain
inside their full actual expressions. Stopped original means are proved before
the expectation limit; first-moment conclusions acquire no second-moment premise.
These are conditional necessary balances for the full augmented auction kernel;
no invariant existence, independent-row closure or depleting-period flow follows. -/
@[clause "18.14" 5]
theorem result_18_14_5_L649 {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Finite J]
    {N : ℕ} {M n : Fin N → ℕ} {V Λ : Fin N → Type*}
    [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
    {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
    (E : CompleteExperiment (A := Fin N) (N := M) (n := n) (V := V) (Λ := Λ) hB)
    (τ : Ω → ℝ≥0) (hτ : 0 < durationMean (μ := μ) τ)
    (stationary : ∀ a c, StationaryCoordinate E τ a c)
    (passage : FirstMomentPassages E τ) (native : NativeBoundaries E) :
    (∀ a c, occupation (μ := μ) τ (fun t ω ↦ writer E a t ω c) +
      pushRate E τ a c = 0) ∧
    (∀ a i,
      OccupationIntegrable (μ := μ) τ (activityTarget E a i) →
      OccupationIntegrable (μ := μ) τ
        (fun t ω ↦ mindActivity (E.observed.path a t ω) i) →
      (E.observed.member a).drift.activity.ν *
        (occupation (μ := μ) τ (activityTarget E a i) -
          occupation (μ := μ) τ (fun t ω ↦ mindActivity (E.observed.path a t ω) i)) +
        pushRate E τ a (.inr (.inl i)) = 0 ∧
        0 ≤ pushRate E τ a (.inr (.inl i))) ∧
    (∀ a i l,
      OccupationIntegrable (μ := μ) τ
        (fun t ω ↦ mindActivity (E.observed.path a t ω) i) →
      OccupationIntegrable (μ := μ) τ
        (fun t ω ↦ mindTrace (E.observed.path a t ω) i l) →
      occupation (μ := μ) τ (fun t ω ↦ mindActivity (E.observed.path a t ω) i) =
        occupation (μ := μ) τ (fun t ω ↦ mindTrace (E.observed.path a t ω) i l)) ∧
    (∀ a i j,
      OccupationIntegrable (μ := μ) τ (rowForce E a i j) →
      OccupationIntegrable (μ := μ) τ (fun t ω ↦ ∑ k, rowMatrix E a i j k t ω *
        mindRelation (E.observed.path a t ω) i k) →
      occupation (μ := μ) τ (rowForce E a i j) =
        occupation (μ := μ) τ (fun t ω ↦ ∑ k, rowMatrix E a i j k t ω *
          mindRelation (E.observed.path a t ω) i k)) ∧
    (∀ a i j,
      OccupationIntegrable (μ := μ) τ (rowForce E a i j) →
      OccupationIntegrable (μ := μ) τ (fun t ω ↦ ∑ k, rowMatrix E a i j k t ω *
        mindRelation (E.observed.path a t ω) i k) →
      (∀ k, OccupationIntegrable (μ := μ) τ (rowMatrix E a i j k)) →
      (∀ k, OccupationIntegrable (μ := μ) τ (fun t ω ↦ rowMatrix E a i j k t ω *
        mindRelation (E.observed.path a t ω) i k)) →
      occupation (μ := μ) τ (rowForce E a i j) =
        (∑ k, occupation (μ := μ) τ (rowMatrix E a i j k) *
          occupation (μ := μ) τ (fun t ω ↦ mindRelation (E.observed.path a t ω) i k)) +
        ∑ k, occupation (μ := μ) τ (fun t ω ↦ rowMatrix E a i j k t ω *
          (mindRelation (E.observed.path a t ω) i k -
            occupation (μ := μ) τ (fun u ξ ↦ mindRelation (E.observed.path a u ξ) i k)))) ∧
    (∀ a i v k, occupation (μ := μ) τ (fun t ω ↦
      (E.observed.member a).drift.presence (mindTrace (E.observed.path a t ω) i) *
      (E.observed.member a).drift.η k *
      (E.observed.member a).drift.response
        (assembledResidual (E.observed.member a).drift (E.observed.input t ω a)
          (E.observed.path a t ω) v) k) = 0) ∧
    (∀ (_hnull : ∀ U : Set Ω, μ U = 0 → MeasurableSet[ℱ 0] U) a i j,
      QuadraticUnstopping E τ a (.inl (i, j)) →
      occupation (μ := μ) τ (fun t ω ↦ 2 * mindRelation (E.observed.path a t ω) i j *
        (rowForce E a i j t ω -
          ∑ k, rowMatrix E a i j k t ω * mindRelation (E.observed.path a t ω) i k)) +
        occupation (μ := μ) τ (originalQV E a (.inl (i, j))) = 0) ∧
    (∀ (_hnull : ∀ U : Set Ω, μ U = 0 → MeasurableSet[ℱ 0] U) a i v k,
      QuadraticUnstopping E τ a (.inr (.inr (.inl (i, k, v)))) →
      occupation (μ := μ) τ (fun t ω ↦ 2 * mindValue (E.observed.path a t ω) i k v *
        ((E.observed.member a).drift.presence (mindTrace (E.observed.path a t ω) i) *
          (E.observed.member a).drift.η k *
          (E.observed.member a).drift.response
            (assembledResidual (E.observed.member a).drift (E.observed.input t ω a)
              (E.observed.path a t ω) v) k)) +
        occupation (μ := μ) τ (originalQV E a (.inr (.inr (.inl (i, k, v))))) = 0) := by
  refine ⟨all_centered_balances E τ stationary passage, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a i hT hx
    exact result_18_11_6_L649 E τ a i hτ (stationary a _) (passage.activity a i)
      (native.activity_upper a i) hT hx
  · intro a i l hx hr
    exact trace_occupation E τ a i l (stationary a _) hx hr
  · intro a i j hF hP
    exact result_18_11_8_L649 E τ a i j (stationary a _) (passage.relation a i j)
      (native.relation_lower a i j) (native.relation_upper a i j) hF hP
  · intro a i j hF hP hH hHW
    exact result_18_11_9_L649 E τ a i j (stationary a _) (passage.relation a i j)
      (native.relation_lower a i j) (native.relation_upper a i j) hF hP hH hHW
  · intro a i v k
    exact result_18_11_10_L649 E τ a i v k (stationary a _) (passage.value a i k v)
      (native.value_lower a i k v) (native.value_upper a i k v)
  · intro hnull a i j sq
    exact result_18_11_11_L618 E hnull τ a i j sq (stationary a _).law
  · intro hnull a i v k sq
    exact result_18_11_12_L618 E hnull τ a i v k sq (stationary a _).law

end
end MindFormal.A648CenteredOccupation
