import MindFormal.Run.A678NativeEncounter.Encounter
import MindFormal.Run.A617Market.WriterRows
import MindFormal.Run.A648CenteredOccupation.FirstMoments

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A678NativeEncounter
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A674GeneralNoise A617Market
open CountableScopeRepair.CompleteProjection
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

def predictionError (a : A) (i : Fin (N a)) (t : ℝ≥0) (ω : Ω) : ℝ :=
  let d := (E.observed.member a).drift
  let s := E.observed.path a t ω
  d.drive (E.observed.input t ω a i) (E.observed.rawMode t ω a i) (mindValue s i) -
    ∑ k, mindRelation s i k * mindActivity s k

def weightedRelation (a : A) (i j : Fin (N a)) (t : ℝ≥0) (ω : Ω) : ℝ :=
  receivedGain E a t ω * mindActivity (E.observed.path a t ω) i *
    mindRelation (E.observed.path a t ω) i j

def weightedPresence (a : A) (i j : Fin (N a)) (t : ℝ≥0) (ω : Ω) : ℝ :=
  receivedGain E a t ω * mindActivity (E.observed.path a t ω) i *
    (E.observed.member a).drift.presence (mindTrace (E.observed.path a t ω) j)

def weightedError (a : A) (i j : Fin (N a)) (t : ℝ≥0) (ω : Ω) : ℝ :=
  receivedGain E a t ω *
    (E.observed.member a).drift.presence (mindTrace (E.observed.path a t ω) j) *
    predictionError E a i t ω

theorem relation_writer (a : A) (i j : Fin (N a)) (t : ℝ≥0) (ω : Ω) :
    writer E a t ω (.inl (i, j)) =
      (1 - (E.observed.member a).drift.β) * weightedError E a i j t ω +
      (E.observed.member a).drift.β *
        (weightedPresence E a i j t ω - weightedRelation E a i j t ω) := by
  dsimp [writer, assembledDrift, weightedError, weightedPresence, weightedRelation,
    receivedGain, predictionError]
  ring

/-- Literal mean-zero innovations are the printed centering condition.
The installed stopped-original-row theorem also gives a sufficient way to
prove it by a first-moment expectation passage, without a global L2 hold. -/
theorem centered_of_unstopping (τ : Ω → ℝ≥0) (a : A)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a))
    (h : A648CenteredOccupation.FirstMomentUnstopping E τ a c) :
    (∫ ω, coordinateInnovation E a c (τ ω) ω ∂μ) = 0 :=
  A648CenteredOccupation.innovation_mean_zero E τ a c h

theorem settled_relation (floor : FloorOnly E) (τ : Ω → ℝ≥0)
    (a : A) (i j : Fin (N a))
    (h : StationaryCoordinate E τ a (.inl (i, j)))
    (hm : (∫ ω, coordinateInnovation E a (.inl (i, j)) (τ ω) ω ∂μ) = 0)
    (hW : OccupationIntegrable (μ := μ) τ (weightedRelation E a i j))
    (hC : OccupationIntegrable (μ := μ) τ (weightedPresence E a i j))
    (hR : OccupationIntegrable (μ := μ) τ (weightedError E a i j)) :
    occupation (μ := μ) τ (weightedRelation E a i j) =
      occupation (μ := μ) τ (weightedPresence E a i j) +
      (1 - (E.observed.member a).drift.β) / (E.observed.member a).drift.β *
        occupation (μ := μ) τ (weightedError E a i j) := by
  have hb := occupation_balance_centered E τ a (.inl (i, j))
    h.initial h.drift h.push h.innovation hm h.law
  rw [pushRate_absent E τ a _ (floor.links a i j) (floor.upper a _), add_zero] at hb
  have hw : (fun t ω ↦ writer E a t ω (.inl (i, j))) =
      fun t ω ↦ (1 - (E.observed.member a).drift.β) * weightedError E a i j t ω -
        (E.observed.member a).drift.β *
          (weightedRelation E a i j t ω - weightedPresence E a i j t ω) := by
    funext t ω
    rw [relation_writer]
    ring
  rw [hw, occupation_sub τ _ _ (hR.const_mul _) ((hW.sub hC).const_mul _),
    occupation_const_mul, occupation_const_mul, occupation_sub τ _ _ hW hC] at hb
  have hβ : (E.observed.member a).drift.β ≠ 0 :=
    (E.admitted a).binding_positive.ne'
  have he : occupation (μ := μ) τ (weightedRelation E a i j) -
      occupation (μ := μ) τ (weightedPresence E a i j) =
      (1 - (E.observed.member a).drift.β) / (E.observed.member a).drift.β *
        occupation (μ := μ) τ (weightedError E a i j) := by
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff hβ).mpr
    linarith
  linarith

theorem settled_value (floor : FloorOnly E) (τ : Ω → ℝ≥0)
    (a : A) (i : Fin (N a)) (k : Fin (n a)) (v : V a)
    (h : StationaryCoordinate E τ a (.inr (.inr (.inl (i, k, v)))))
    (hm : (∫ ω, coordinateInnovation E a (.inr (.inr (.inl (i, k, v))))
      (τ ω) ω ∂μ) = 0) :
    occupation (μ := μ) τ (fun t ω ↦
      (E.observed.member a).drift.presence (mindTrace (E.observed.path a t ω) i) *
      (E.observed.member a).drift.η k * (E.observed.member a).drift.response
        (assembledResidual (E.observed.member a).drift (E.observed.input t ω a)
          (E.observed.path a t ω) v) k) = 0 := by
  have hb := value_occupation E τ a i v k h (floor.values a i k v) (floor.upper a _)
  simpa only [innovationRate, hm, zero_div, add_zero] using hb

theorem settled_activity (floor : FloorOnly E) (τ : Ω → ℝ≥0)
    (hτ : 0 < durationMean (μ := μ) τ) (a : A) (i : Fin (N a))
    (h : StationaryCoordinate E τ a (.inr (.inl i)))
    (hm : (∫ ω, coordinateInnovation E a (.inr (.inl i)) (τ ω) ω ∂μ) = 0)
    (hT : OccupationIntegrable (μ := μ) τ (activityTarget E a i))
    (hx : OccupationIntegrable (μ := μ) τ
      (fun t ω ↦ mindActivity (E.observed.path a t ω) i)) :
    occupation (μ := μ) τ (fun t ω ↦ mindActivity (E.observed.path a t ω) i) -
      occupation (μ := μ) τ (activityTarget E a i) =
      pushRate E τ a (.inr (.inl i)) / (E.observed.member a).drift.activity.ν ∧
    0 ≤ pushRate E τ a (.inr (.inl i)) := by
  have hb := activity_occupation E τ a i h hT hx
  simp only [innovationRate, hm, zero_div, add_zero] at hb
  refine ⟨(eq_div_iff (E.observed.member a).drift.activity.ν_pos.ne').mpr ?_,
    pushRate_nonnegative E τ hτ a _ (floor.upper a _)⟩
  linarith

end
end MindFormal.A678NativeEncounter
