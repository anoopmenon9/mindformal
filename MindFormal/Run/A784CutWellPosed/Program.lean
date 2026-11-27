import MindFormal.Run.A784CutWellPosed.Complete
import MindFormal.Run.A784CutWellPosed.Cross
import MindFormal.Run.A775KilledProbe.Segment
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Exogenous programs, the group of an experiment's complete entering information, and its
constructed native run under any program.

An admissible program (`Admissible`: measurable, bounded on every finite horizon, nonnegative,
zero off the sensed contents) is a causal world reading the same input whatever the acts
(`programWorld`). Every complete experiment whose world is a program has an admissible program
(`admissible_of_exogenous`). The group of an experiment (`startGroup`) keeps its members,
admissions, entering state, both remaining releases and live pulses, in any world. On a ground
with every null set known at time zero and a right-continuous filtration, every group with a
world bounded on finite horizons has its canonical constructed run (`runOf`), a complete native
experiment with only the activity floor whose paths are the canonical continuation's
(`runOf_identifies`). -/

namespace MindFormal.A784CutWellPosed
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter GroupsWorld GroupsWorld.PrimitiveGroup
  A775KilledProbe
open scoped NNReal Topology
attribute [local instance] Classical.propDecidable

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- An admissible exogenous program for minds with the sensed sets `sensed`. -/
structure Admissible (sensed : (a : A) → Finset (Fin (N a))) (u : Program A N) : Prop where
  measurable : Measurable u
  bounded : ∀ H : ℝ≥0, ∃ U : ℝ, 0 ≤ U ∧ ∀ t ≤ H, ‖u t‖ ≤ U
  nonnegative : ∀ t, 0 ≤ u t
  off_sensed : ∀ t a i, i ∉ sensed a → u t a i = 0

/-- The causal world of a program: it emits the program's input whatever the acts. -/
def programWorld {sensed : (a : A) → Finset (Fin (N a))} {u : Program A N}
    (hu : Admissible sensed u) : PrimitiveWorld μ ℱ sensed where
  emit t _ _ := u t
  joint := hu.measurable.comp measurable_fst
  progressive _ := hu.measurable.comp (measurable_subtype_coe.comp measurable_fst)
  common_bound := .of_forall fun _ _ H ↦ hu.bounded H
  nonnegative t _ _ := hu.nonnegative t
  off_sensed t _ _ a i hi := hu.off_sensed t a i hi

omit [Fintype A] [Countable J] in
/-- A program measurable on every bounded horizon is measurable. -/
theorem measurable_of_horizons [Finite A] {u : Program A N}
    (h : ∀ k : ℕ, Measurable fun s : Iic (k : ℝ≥0) ↦ u s) : Measurable u := by
  have := Fintype.ofFinite A
  have hk (k : ℕ) : Measurable fun t : ℝ≥0 ↦ u (min t k) :=
    (h k).comp (show Measurable fun t : ℝ≥0 ↦
      (⟨min t k, mem_Iic.mpr (min_le_right _ _)⟩ : Iic (k : ℝ≥0)) from
        (measurable_id.min measurable_const).subtype_mk)
  refine measurable_of_tendsto_metrizable hk (tendsto_pi_nhds.mpr fun t ↦ ?_)
  refine tendsto_atTop_of_eventually_const (i₀ := ⌈t⌉₊) fun k hk ↦ ?_
  rw [min_eq_left ((Nat.le_ceil t).trans (by exact_mod_cast hk))]

omit [Countable J] in
/-- **The program of a complete experiment is admissible.** -/
theorem admissible_of_exogenous (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V)
    (Λ := Λ) hB) {u : Program A N} (hu : Exogenous E u) :
    Admissible (fun a ↦ (E.observed.member a).sensed) u := by
  have hin : ∀ t ω, E.observed.input t ω = u t := fun t ω ↦
    (E.receipts.actual t ω).trans (hu t _ ω)
  obtain ⟨ω₀, hω₀⟩ := E.observed.input_locallyBounded.exists
  refine ⟨measurable_of_horizons fun k ↦ ?_, fun H ↦ ?_, fun t ↦ ?_, fun t a i hi ↦ ?_⟩
  · have hp := (E.observed.input_progressive k).measurable
    have he : (fun p : Iic (k : ℝ≥0) × Ω ↦ E.observed.input p.1 p.2) = fun p ↦ u p.1 :=
      funext fun p ↦ hin _ _
    rw [he] at hp
    exact hp.comp (measurable_id.prodMk (measurable_const (a := ω₀)))
  · obtain ⟨U, hU⟩ := hω₀ H
    exact ⟨max U 0, le_max_right _ _, fun t ht ↦ (hin t ω₀ ▸ hU t ht).trans (le_max_left _ _)⟩
  · exact hin t ω₀ ▸ E.observed.input_nonnegative t ω₀
  · exact hin t ω₀ ▸ E.observed.input_sensed t ω₀ a i hi

/-- Before a boundary one program, from it on another. -/
def switchProgram (c : ℝ≥0) (u v : Program A N) : Program A N :=
  fun t ↦ if t < c then u t else v t

theorem Admissible.switch {sensed : (a : A) → Finset (Fin (N a))} {u v : Program A N}
    (hu : Admissible sensed u) (hv : Admissible sensed v) (c : ℝ≥0) :
    Admissible sensed (switchProgram c u v) := by
  refine ⟨Measurable.ite measurableSet_Iio hu.measurable hv.measurable, fun H ↦ ?_,
    fun t ↦ ?_, fun t a i hi ↦ ?_⟩
  · obtain ⟨U, hU0, hU⟩ := hu.bounded H
    obtain ⟨U', hU0', hU'⟩ := hv.bounded H
    refine ⟨max U U', le_max_of_le_left hU0, fun t ht ↦ ?_⟩
    unfold switchProgram
    split_ifs
    · exact (hU t ht).trans (le_max_left _ _)
    · exact (hU' t ht).trans (le_max_right _ _)
  · unfold switchProgram
    split_ifs
    · exact hu.nonnegative t
    · exact hv.nonnegative t
  · unfold switchProgram
    split_ifs
    · exact hu.off_sensed t a i hi
    · exact hv.off_sensed t a i hi

/-- A program's input at one time, held: admissible. -/
theorem Admissible.hold {sensed : (a : A) → Finset (Fin (N a))} {u : Program A N}
    (hu : Admissible sensed u) (s : ℝ≥0) : Admissible sensed (fun _ ↦ u s) := by
  refine ⟨measurable_const, fun _ ↦ ⟨‖u s‖, norm_nonneg _, fun _ _ ↦ le_rfl⟩,
    fun _ ↦ hu.nonnegative s, fun _ a i hi ↦ hu.off_sensed s a i hi⟩

/-- The group of an experiment's complete entering information: its members and admissions,
entering state, both remaining releases and live pulses, in the world `W`. -/
def startGroup (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (W : PrimitiveWorld μ ℱ (fun a ↦ (E.observed.member a).sensed)) :
    PrimitiveGroup μ ℱ A N n V Λ J where
  member := E.observed.member
  admission := E.admitted
  start a := E.observed.path a 0
  start_measurable a := E.observed.adapted a 0
  start_physical a := E.observed.physical.mono fun _ h ↦ h a 0
  release := E.observed.release
  release_measurable := E.observed.release_measurable
  pulseRemaining := E.observed.pulseRemaining
  pulse_measurable := E.observed.pulse_measurable
  world := W

variable [ℱ.IsRightContinuous] (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)

/-- The canonical native continuation of a group. -/
def canonicalRun (G : PrimitiveGroup μ ℱ A N n V Λ J) : NativeContinuation G hB :=
  (exists_canonical G hB hnull).choose

theorem canonicalRun_identifies (G : PrimitiveGroup μ ℱ A N n V Λ J) :
    ∀ᵐ ω ∂μ, ∀ (k : ℕ) a (t : ℝ≥0), t ≤ k →
      (canonicalRun (hB := hB) hnull G).path a t ω = (G.finalStage hB k hnull).state a t ω :=
  (exists_canonical G hB hnull).choose_spec

/-- Its regulator: every member's original equation with its minimal push. -/
def canonicalReg (G : PrimitiveGroup μ ℱ A N n V Λ J) :
    (canonicalRun (hB := hB) hnull G).Regulator :=
  Classical.choice ((canonicalRun (hB := hB) hnull G).exists_regulator hnull)

/-- A world bounded on every finite horizon, whatever the acts. -/
def WorldBound (G : PrimitiveGroup μ ℱ A N n V Λ J) (U : ℕ → ℕ) : Prop :=
  ∀ k : ℕ, ∀ t ≤ (k : ℝ≥0), ∀ h ω, ‖G.world.read t h ω‖ ≤ (U k : ℝ≥0)

/-- **The constructed native run of a group**, a complete native experiment. -/
def runOf (G : PrimitiveGroup μ ℱ A N n V Λ J) (U : ℕ → ℕ) (hU : WorldBound G U) :
    CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB :=
  Builder.complete (canonicalReg (hB := hB) hnull G) U fun k t ht ω a ↦
    (norm_le_pi_norm ((canonicalRun (hB := hB) hnull G).rawInput t ω) a).trans (hU k t ht _ ω)

theorem runOf_floorOnly (G : PrimitiveGroup μ ℱ A N n V Λ J) (U : ℕ → ℕ)
    (hU : WorldBound G U) : A674GeneralNoise.FloorOnly (runOf (hB := hB) hnull G U hU) :=
  Builder.complete_floorOnly _ _ _

theorem runOf_identifies (G : PrimitiveGroup μ ℱ A N n V Λ J) (U : ℕ → ℕ)
    (hU : WorldBound G U) :
    ∀ᵐ ω ∂μ, ∀ (k : ℕ) a (t : ℝ≥0), t ≤ k →
      (runOf (hB := hB) hnull G U hU).observed.path a t ω =
        (G.finalStage hB k hnull).state a t ω :=
  canonicalRun_identifies (hB := hB) hnull G

theorem runOf_initial (G : PrimitiveGroup μ ℱ A N n V Λ J) (U : ℕ → ℕ)
    (hU : WorldBound G U) :
    ∀ᵐ ω ∂μ, ∀ a, (runOf (hB := hB) hnull G U hU).observed.path a 0 ω = G.start a ω :=
  (canonicalRun (hB := hB) hnull G).initial

/-- The horizon bounds of an admissible program. -/
def programBound {sensed : (a : A) → Finset (Fin (N a))} {u : Program A N}
    (hu : Admissible sensed u) (k : ℕ) : ℕ :=
  ⌈(hu.bounded k).choose⌉₊

omit [Countable J] [ℱ.IsRightContinuous] in
theorem programBound_spec {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
    {u : Program A N} (hu : Admissible (fun a ↦ (E.observed.member a).sensed) u) :
    WorldBound (startGroup E (programWorld (μ := μ) (ℱ := ℱ) hu)) (programBound hu) := by
  intro k t ht h ω
  have h1 := (hu.bounded k).choose_spec.2 t ht
  exact h1.trans (by exact_mod_cast Nat.le_ceil _)

/-- **The constructed run of an experiment's complete entering information under a program.** -/
def programRun (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    {u : Program A N} (hu : Admissible (fun a ↦ (E.observed.member a).sensed) u) :
    CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB :=
  runOf hnull (startGroup E (programWorld hu)) (programBound hu) (programBound_spec hu)

theorem programRun_exogenous (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V)
    (Λ := Λ) hB) {u : Program A N} (hu : Admissible (fun a ↦ (E.observed.member a).sensed) u) :
    Exogenous (programRun hnull E hu) u := fun _ _ _ ↦ rfl

end
end MindFormal.A784CutWellPosed
