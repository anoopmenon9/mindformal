import MindFormal.Run.A678NativeEncounter.Writers
import MindFormal.Run.A641Practice.Writers

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A678NativeRoles
noncomputable section
open MeasureTheory ProbabilityTheory GroupsWorld A674GeneralNoise A617Market
open A678NativeEncounter A641Practice Set
open CountableScopeRepair.CompleteProjection
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal BigOperators

section State
variable {C T L : Type*} {k : ℕ} [Fintype C] [Fintype L]

/-- Same-state subtraction of every complete native writer. Both II
terms and the changed residual-dependent gain are retained. The residual
shift is the primary reward shift because D4's velocity is input-independent
at the same state. Changed ordinary input and actual focus enter I's entire
self-including pool, not a held target or a single competing content. -/
def StateChanges (d : MindDriftData C k T L) (u q u' q' : C → ℝ)
    (s : MindState C k T L) : Prop :=
  (∀ a b, assembledResidual d u' s a b =
    assembledResidual d u s a b + (d.reward u' b - d.reward u b)) ∧
  (∀ i b a,
    assembledDrift d u' q' s (.inr (.inr (.inl (i,b,a)))) -
      assembledDrift d u q s (.inr (.inr (.inl (i,b,a)))) =
    d.presence (mindTrace s i) * d.η b *
      (d.response (fun h ↦ assembledResidual d u s a h +
          (d.reward u' h - d.reward u h)) b - d.response (assembledResidual d u s a) b)) ∧
  (∀ i j, assembledDrift d u' q' s (.inl (i,j)) - assembledDrift d u q s (.inl (i,j)) =
    fullRelationBracket d u' q' s i j * d.gain (fun a b ↦ |assembledResidual d u' s a b|) -
      fullRelationBracket d u q s i j * d.gain (fun a b ↦ |assembledResidual d u s a b|)) ∧
  (∀ i, assembledDrift d u' q' s (.inr (.inl i)) - assembledDrift d u q s (.inr (.inl i)) =
    d.activity.ν * (normalizedTarget d.activity.σ d.activity.g (assembledInputs d u' q' s) i -
      normalizedTarget d.activity.σ d.activity.g (assembledInputs d u q s) i)) ∧
  (∀ i l, assembledDrift d u' q' s (.inr (.inr (.inr (i,l)))) =
    assembledDrift d u q s (.inr (.inr (.inr (i,l)))))

theorem state_changes (d : MindDriftData C k T L) (u q u' q' : C → ℝ)
    (s : MindState C k T L) : StateChanges d u q u' q' s := by
  have hr (a : T) : assembledResidual d u' s a =
      fun b ↦ assembledResidual d u s a b + (d.reward u' b - d.reward u b) := by
    funext b
    unfold assembledResidual
    ring
  refine ⟨fun a b ↦ congrFun (hr a) b, ?_, ?_, ?_, ?_⟩
  · intro i b a
    dsimp only [assembledDrift, Sum.elim_inr, Sum.elim_inl]
    rw [hr]
    ring
  · intro i j
    rfl
  · intro i
    dsimp only [assembledDrift, Sum.elim_inr, Sum.elim_inl]
    ring
  · intro i l
    rfl

/-- A local rate change multiplies the entire presence-weighted lesson.
Its sign is not promoted to an eventual performance sign. -/
theorem rate_change (d : MindDriftData C k T L) (u q : C → ℝ)
    (s : MindState C k T L) (i : C) (b : Fin k) (a : T) (η' : Fin k → ℝ) :
    assembledDrift {d with η := η'} u q s (.inr (.inr (.inl (i,b,a)))) -
      assembledDrift d u q s (.inr (.inr (.inl (i,b,a)))) =
      (η' b - d.η b) * fullValueLesson d u s i b a :=
  learning_rate_difference d u q s i b a η'

theorem gain_change (d : MindDriftData C k T L) (u q : C → ℝ)
    (s : MindState C k T L) (i j : C) (M : (T → Fin k → ℝ) → ℝ) :
    assembledDrift {d with gain := M} u q s (.inl (i,j)) -
      assembledDrift d u q s (.inl (i,j)) =
      fullRelationBracket d u q s i j *
        (M (fun a b ↦ |assembledResidual d u s a b|) -
          d.gain (fun a b ↦ |assembledResidual d u s a b|)) := by
  dsimp only [assembledDrift, Sum.elim_inl, fullRelationBracket, assembledResidual,
    assembledPresenceRate]
  ring

end State

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- Finite expected increments keep the original innovation mean and
actual floor push. No stationarity, stopping-time bound or mean-zero
inference from localization is inserted. The innovation is the installed
complete-experiment innovation, identified by its original stopped rows. -/
theorem finite_increment (τ : Ω → ℝ≥0) (a : A)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a))
    (h0 : Integrable (fun ω ↦ E.observed.path a 0 ω c) μ)
    (hd : Integrable (fun ω ↦ ∫ s in Ioc 0 (τ ω), writer E a s ω c ∂timeMeasure) μ)
    (hp : Integrable (fun ω ↦ E.observed.push a (τ ω) ω c) μ)
    (hi : Integrable (fun ω ↦ coordinateInnovation E a c (τ ω) ω) μ) :
    (∫ ω, E.observed.path a (τ ω) ω c ∂μ) - (∫ ω, E.observed.path a 0 ω c ∂μ) =
      (∫ ω, ∫ s in Ioc 0 (τ ω), writer E a s ω c ∂timeMeasure ∂μ) +
        (∫ ω, E.observed.push a (τ ω) ω c ∂μ) +
        (∫ ω, coordinateInnovation E a c (τ ω) ω ∂μ) := by
  have he : (fun ω ↦ E.observed.path a (τ ω) ω c) =
      fun ω ↦ E.observed.path a 0 ω c +
        (∫ s in Ioc 0 (τ ω), writer E a s ω c ∂timeMeasure) +
        E.observed.push a (τ ω) ω c + coordinateInnovation E a c (τ ω) ω := by
    funext ω
    unfold coordinateInnovation
    ring
  have hs := integral_add ((h0.add hd).add hp) hi
  have hs' := integral_add (h0.add hd) hp
  have hs'' := integral_add h0 hd
  simp only [Pi.add_apply] at hs hs' hs''
  rw [he, hs, hs', hs'']
  ring

/-- Every writer is an actual complete-experiment writer. The settled
equalities are conditional exactly on equal endpoint laws, integrability
and true zero innovation means; they assert no existence or attraction. -/
structure ContinuingWriters (floor : FloorOnly E) : Prop where
  dynamics : ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, ∃ k : ℕ,
    T ≤ (E.equations.window k).time ω ∧ ∀ a,
      IntegrableOn (fun s ↦ writer E a s ω) (Ioc 0 T) timeMeasure ∧
      ∀ t : ℝ≥0, t ≤ T →
      E.observed.path a t ω = E.observed.path a 0 ω +
        (∫ s in (0 : ℝ)..(t : ℝ), writer E a s.toNNReal ω) +
        E.observed.push a t ω + fun i ↦ GivenCompleteHistory.innovation E k a i ω t
  changes : ∀ a t ω (u' q' : Fin (N a) → ℝ),
    StateChanges (E.observed.member a).drift (E.observed.input t ω a)
      (E.observed.rawMode t ω a) u' q' (E.observed.path a t ω)
  relation : ∀ a i j t ω, writer E a t ω (.inl (i,j)) =
    (1 - (E.observed.member a).drift.β) * weightedError E a i j t ω +
      (E.observed.member a).drift.β *
        (weightedPresence E a i j t ω - weightedRelation E a i j t ω)
  settledRelation : ∀ τ a i j, StationaryCoordinate E τ a (.inl (i,j)) →
    (∫ ω, coordinateInnovation E a (.inl (i,j)) (τ ω) ω ∂μ) = 0 →
    OccupationIntegrable (μ := μ) τ (weightedRelation E a i j) →
    OccupationIntegrable (μ := μ) τ (weightedPresence E a i j) →
    OccupationIntegrable (μ := μ) τ (weightedError E a i j) →
    occupation (μ := μ) τ (weightedRelation E a i j) =
      occupation (μ := μ) τ (weightedPresence E a i j) +
      (1 - (E.observed.member a).drift.β) / (E.observed.member a).drift.β *
        occupation (μ := μ) τ (weightedError E a i j)
  settledValue : ∀ τ a i k v,
    StationaryCoordinate E τ a (.inr (.inr (.inl (i,k,v)))) →
    (∫ ω, coordinateInnovation E a (.inr (.inr (.inl (i,k,v)))) (τ ω) ω ∂μ) = 0 →
    occupation (μ := μ) τ (fun t ω ↦
      (E.observed.member a).drift.presence (mindTrace (E.observed.path a t ω) i) *
        (E.observed.member a).drift.η k * (E.observed.member a).drift.response
          (assembledResidual (E.observed.member a).drift (E.observed.input t ω a)
            (E.observed.path a t ω) v) k) = 0
  settledActivity : ∀ τ, 0 < durationMean (μ := μ) τ → ∀ a i,
    StationaryCoordinate E τ a (.inr (.inl i)) →
    (∫ ω, coordinateInnovation E a (.inr (.inl i)) (τ ω) ω ∂μ) = 0 →
    OccupationIntegrable (μ := μ) τ (activityTarget E a i) →
    OccupationIntegrable (μ := μ) τ (fun t ω ↦ mindActivity (E.observed.path a t ω) i) →
    occupation (μ := μ) τ (fun t ω ↦ mindActivity (E.observed.path a t ω) i) -
      occupation (μ := μ) τ (activityTarget E a i) =
        pushRate E τ a (.inr (.inl i)) / (E.observed.member a).drift.activity.ν ∧
      0 ≤ pushRate E τ a (.inr (.inl i))
  rate : ∀ a t ω i b v (η' : Fin (n a) → ℝ),
    let d := (E.observed.member a).drift
    let u := E.observed.input t ω a
    let q := E.observed.rawMode t ω a
    let s := E.observed.path a t ω
    assembledDrift {d with η := η'} u q s (.inr (.inr (.inl (i,b,v)))) -
      assembledDrift d u q s (.inr (.inr (.inl (i,b,v)))) =
      (η' b - d.η b) * fullValueLesson d u s i b v
  gain : ∀ a t ω i j (M : (V a → Fin (n a) → ℝ) → ℝ),
    let d := (E.observed.member a).drift
    let u := E.observed.input t ω a
    let q := E.observed.rawMode t ω a
    let s := E.observed.path a t ω
    assembledDrift {d with gain := M} u q s (.inl (i,j)) -
      assembledDrift d u q s (.inl (i,j)) =
      fullRelationBracket d u q s i j *
        (M (fun v b ↦ |assembledResidual d u s v b|) -
          d.gain (fun v b ↦ |assembledResidual d u s v b|))

theorem continuing_writers (floor : FloorOnly E) : ContinuingWriters E floor := by
  refine ⟨?_, fun a t ω u' q' ↦ state_changes _ _ _ u' q' _,
    relation_writer E, settled_relation E floor, settled_value E floor,
    settled_activity E floor, (fun _ _ _ i b v η' ↦ rate_change _ _ _ _ i b v η'),
    (fun _ _ _ i j M ↦ gain_change _ _ _ _ i j M)⟩
  have hw (a : A) (ω : Ω) : GivenCompleteHistory.writer E a ω =
      fun t ↦ writer E a t ω := rfl
  simpa only [hw] using GivenCompleteHistory.finite_horizon_dynamics E

end
end MindFormal.A678NativeRoles
