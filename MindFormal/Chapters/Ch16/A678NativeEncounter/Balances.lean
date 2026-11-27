import MindTag
import MindFormal.Run.A678NativeEncounter.Writers

set_option linter.style.header false

namespace MindFormal.A678NativeEncounter
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A674GeneralNoise A617Market
open CountableScopeRepair.CompleteProjection
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

omit [Finite J] in
/-- 19.13.6, OM1.2; L679. P: any supplied well-posed complete native
encounter on its original finite Brownian ground, any member and relation.
H: ordinary activity floors only; stationary incoming/outgoing coordinate
laws, the printed finite occupation moments, and true mean-zero actual
innovation at the encounter end. The latter is exactly the printed noise
mean hold; centered_of_unstopping gives a checked sufficient original-row
first-moment passage. Supplied proof steps: none. C: the displayed settled
relation equality with actual gain, receiver activity, sender presence and
full prediction error inside every product. No independence, constant gain,
finite history, frozen value/pulse or signed-coordinate regulator is added. -/
@[clause "19.13" 6]
theorem result_19_13_6_L679 (floor : FloorOnly E) (τ : Ω → ℝ≥0)
    (a : A) (i j : Fin (N a))
    (h : StationaryCoordinate E τ a (.inl (i, j)))
    (hm : (∫ ω, coordinateInnovation E a (.inl (i, j)) (τ ω) ω ∂μ) = 0)
    (hW : OccupationIntegrable (μ := μ) τ (weightedRelation E a i j))
    (hC : OccupationIntegrable (μ := μ) τ (weightedPresence E a i j))
    (hR : OccupationIntegrable (μ := μ) τ (weightedError E a i j)) :
    occupation (μ := μ) τ (weightedRelation E a i j) =
      occupation (μ := μ) τ (weightedPresence E a i j) +
      (1 - (E.observed.member a).drift.β) / (E.observed.member a).drift.β *
        occupation (μ := μ) τ (weightedError E a i j) :=
  settled_relation E floor τ a i j h hm hW hC hR

omit [Finite J] in
/-- 19.13.7, OM1.2; L679. P: each actual content, value kind and horizon
of the same complete native encounter. H: ordinary zero activity floor,
stationary coordinate endpoint law, finite moments and the printed true
mean-zero actual innovation condition. Supplied proof steps: none. C: the
occupation mean of this kind's complete presence-times-rate-times-response
writer is zero. The residual includes every presence derivative, value,
horizon and actual received delivery. The theorem quantifies each kind and
horizon separately and supplies no payoff calibration or best response. -/
@[clause "19.13" 7]
theorem result_19_13_7_L679 (floor : FloorOnly E) (τ : Ω → ℝ≥0)
    (a : A) (i : Fin (N a)) (k : Fin (n a)) (v : V a)
    (h : StationaryCoordinate E τ a (.inr (.inr (.inl (i, k, v)))))
    (hm : (∫ ω, coordinateInnovation E a (.inr (.inr (.inl (i, k, v))))
      (τ ω) ω ∂μ) = 0) :
    occupation (μ := μ) τ (fun t ω ↦
      (E.observed.member a).drift.presence (mindTrace (E.observed.path a t ω) i) *
      (E.observed.member a).drift.η k * (E.observed.member a).drift.response
        (assembledResidual (E.observed.member a).drift (E.observed.input t ω a)
          (E.observed.path a t ω) v) k) = 0 :=
  settled_value E floor τ a i k v h hm

/-- 19.13.8, OM1.2; L679. P: every retained trace of a supplied complete
native encounter with its actual arbitrary finite duration. H: equal
endpoint laws and the printed finite coordinate and occupation moments.
Supplied proof steps: none. C: that trace's occupation mean equals its
activity mean. D4's zero innovation follows from native admission and its
zero push from normal reflection; no additional noise-mean premise,
equilibrium existence, finite-memory reduction or held writer is used. -/
@[clause "19.13" 8]
theorem result_19_13_8_L679 (τ : Ω → ℝ≥0) (a : A) (i : Fin (N a)) (l : Λ a)
    (h : StationaryCoordinate E τ a (.inr (.inr (.inr (i, l)))))
    (hx : OccupationIntegrable (μ := μ) τ
      (fun t ω ↦ mindActivity (E.observed.path a t ω) i))
    (hr : OccupationIntegrable (μ := μ) τ
      (fun t ω ↦ mindTrace (E.observed.path a t ω) i l)) :
    occupation (μ := μ) τ (fun t ω ↦ mindTrace (E.observed.path a t ω) i l) =
      occupation (μ := μ) τ (fun t ω ↦ mindActivity (E.observed.path a t ω) i) :=
  (trace_occupation E τ a i l h hx hr).symm

omit [Finite J] in
/-- 19.13.9, OM1.2; L679. P: any actual activity coordinate in the complete
native encounter. H: positive finite mean duration, stationary endpoints,
the printed finite moments and true zero-mean actual innovation, ordinary
zero-floor reflection, and target/activity occupation integrability.
Supplied proof steps: none. C: mean activity minus the complete target is
the nonnegative actual floor-push rate divided by nu. The target retains
every competitor, all moving relations/values/traces, native focus and
strict-past causal deliveries. No upper cap or zero-floor charge is assumed. -/
@[clause "19.13" 9]
theorem result_19_13_9_L679 (floor : FloorOnly E) (τ : Ω → ℝ≥0)
    (hτ : 0 < durationMean (μ := μ) τ) (a : A) (i : Fin (N a))
    (h : StationaryCoordinate E τ a (.inr (.inl i)))
    (hm : (∫ ω, coordinateInnovation E a (.inr (.inl i)) (τ ω) ω ∂μ) = 0)
    (hT : OccupationIntegrable (μ := μ) τ (activityTarget E a i))
    (hx : OccupationIntegrable (μ := μ) τ
      (fun t ω ↦ mindActivity (E.observed.path a t ω) i)) :
    occupation (μ := μ) τ (fun t ω ↦ mindActivity (E.observed.path a t ω) i) -
      occupation (μ := μ) τ (activityTarget E a i) =
      pushRate E τ a (.inr (.inl i)) / (E.observed.member a).drift.activity.ν ∧
    0 ≤ pushRate E τ a (.inr (.inl i)) :=
  settled_activity E floor τ hτ a i h hm hT hx

end
end MindFormal.A678NativeEncounter
