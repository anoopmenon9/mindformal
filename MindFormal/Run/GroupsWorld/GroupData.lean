import MindFormal.Run.GroupsWorld.GlobalContinuation
import MindFormal.Run.GroupsWorld.CausalInputs
import MindFormal.Run.GroupsWorld.ClockStops
import MindFormal.Run.GroupsWorld.InheritedModes
import MindFormal.Run.GroupsWorld.InheritedStops
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! Primitive heterogeneous members on a common original ground. The
data contain their native parameters, preparation and causal receipt program;
the countable-source continuations are subsequently constructed outputs. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
open ItoFiltration

variable {Ω A : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {J : Type*} [Countable J] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}

abbrev GroupClockHistories (A : Type*) (N : A → ℕ) := (a : A) → ClockHistories (N a)

def emptyGroupClocks (A : Type*) (N : A → ℕ) : GroupClockHistories A N :=
  fun a ↦ emptyClocks (N a)

structure PrimitiveGroup (μ : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (A : Type*) [Fintype A] (N n : A → ℕ) (V Λ : A → Type*)
    [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)] (J : Type*) where
  member : (a : A) → EquationInstance (N a) (n a) (V a) (Λ a) J
  admission : ∀ a, HSInstanceAdmission (member a)
  start : (a : A) → Ω → MindState (Fin (N a)) (n a) (V a) (Λ a)
  start_measurable : ∀ a, StronglyMeasurable[ℱ 0] (start a)
  start_physical : ∀ a, ∀ᵐ ω ∂μ, PhysicalMindState (start a ω)
  release : (a : A) → Ω → Bool → ℝ≥0
  release_measurable : ∀ a, Measurable[ℱ 0] (release a)
  pulseRemaining : (a : A) → Ω → Fin (N a) → ℝ≥0
  pulse_measurable : ∀ a, Measurable[ℱ 0] (pulseRemaining a)
  world : PrimitiveWorld μ ℱ (fun a ↦ (member a).sensed)

theorem progressive_group_apply {u : ℝ≥0 → Ω → GroupInput A N}
    (hu : Progressive ℱ u) (a : A) : Progressive ℱ (fun t ω ↦ u t ω a) := by
  intro t
  exact (continuous_apply a).comp_stronglyMeasurable (hu t)

omit [IsProbabilityMeasure μ] in
theorem locallyBounded_group_apply {u : ℝ≥0 → Ω → GroupInput A N}
    (hu : ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, ∃ R : ℝ, ∀ t ≤ T, ‖u t ω‖ ≤ R)
    (a : A) : ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, ∃ R : ℝ, ∀ t ≤ T, ‖u t ω a‖ ≤ R := by
  filter_upwards [hu] with ω hω T
  obtain ⟨R, hR⟩ := hω T
  exact ⟨R, fun t ht ↦ (norm_le_pi_norm (u t ω) a).trans (hR t ht)⟩

namespace PrimitiveGroup

variable (G : PrimitiveGroup μ ℱ A N n V Λ J) (hB : BrownianFiltration μ ℱ B)

/-- A stage consists of causal receipt/mode programs and their constructed
original-ground responses. It is an intermediate output, not primitive data. -/
structure Stage where
  time : Ω → WithTop ℝ≥0
  stop : IsStoppingTime ℱ time
  hist : Ω → GroupClockHistories A N
  known : KnownAt ℱ time (emptyGroupClocks A N) hist
  input : ℝ≥0 → Ω → GroupInput A N
  input_progressive : Progressive ℱ input
  input_locallyBounded : ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, ∃ R : ℝ, ∀ t ≤ T, ‖input t ω‖ ≤ R
  input_nonnegative : ∀ t ω, 0 ≤ input t ω
  mode : ℝ≥0 → Ω → GroupInput A N
  mode_progressive : Progressive ℱ mode
  mode_binary : ∀ t ω a i, mode t ω a i ∈ ({0, 1} : Set ℝ)
  response : ∀ a, NativeGlobalRealization (extendMindData (G.member a).drift)
    (G.admission a).nativeLoading hB (G.start a)
    (fun t ω ↦ input t ω a) (fun t ω ↦ mode t ω a)

variable {G hB}

def Stage.state (st : G.Stage hB) (a : A) := (st.response a).path

theorem Stage.continuous (st : G.Stage hB) (a : A) (ω : Ω) :
    Continuous fun t ↦ st.state a t ω := (st.response a).continuous ω

theorem Stage.adapted (st : G.Stage hB) (a : A) : StronglyAdapted ℱ (st.state a) :=
  (st.response a).adapted

variable (G hB)

def stageOfInputs [ℱ.IsRightContinuous]
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (θ : Ω → WithTop ℝ≥0) (hθ : IsStoppingTime ℱ θ)
    (h : Ω → GroupClockHistories A N) (hh : KnownAt ℱ θ (emptyGroupClocks A N) h)
    (u q : ℝ≥0 → Ω → GroupInput A N) (hu : Progressive ℱ u) (hq : Progressive ℱ q)
    (hlocal : ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, ∃ R : ℝ, ∀ t ≤ T, ‖u t ω‖ ≤ R)
    (hun : ∀ t ω, 0 ≤ u t ω) (hqb : ∀ t ω a i, q t ω a i ∈ ({0, 1} : Set ℝ)) :
    G.Stage hB where
  time := θ
  stop := hθ
  hist := h
  known := hh
  input := u
  input_progressive := hu
  input_locallyBounded := hlocal
  input_nonnegative := hun
  mode := q
  mode_progressive := hq
  mode_binary := hqb
  response a := Classical.choice (exists_native_global_realization
    (extendMindData (G.member a).drift)
    (extendMindData_regular _ (G.admission a).physical_regular) (G.admission a).nativeLoading hB
    (fun t ω ↦ u t ω a) (fun t ω ↦ q t ω a)
    (progressive_group_apply hu a) (progressive_group_apply hq a)
    (locallyBounded_group_apply hlocal a)
    (fun t ω ↦ binary_mode_norm (hqb t ω a)) hnull (G.start_measurable a))

def baseStage [ℱ.IsRightContinuous]
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) : G.Stage hB :=
  G.stageOfInputs hB hnull (fun _ ↦ 0) (isStoppingTime_const ℱ 0)
    (fun _ ↦ emptyGroupClocks A N) (knownAt_const _ _)
    (fun t ω ↦ G.world.read t (fun a ↦ emptyGroupClocks A N a false) ω)
    (fun t ω a ↦ enteringPulse (G.pulseRemaining a) t ω)
    (G.world.read_progressive _) (by
      intro T
      have hp a := enteringPulse_progressive (G.pulse_measurable a) T
      let : MeasurableSpace Ω := ℱ T
      exact (Measurable.of_eval fun a ↦
        (hp a).measurable).stronglyMeasurable)
    (G.world.read_locallyBounded _) (fun t ω ↦ G.world.nonnegative t _ ω)
    (fun t ω a i ↦ enteringPulse_binary _ t ω i)

end PrimitiveGroup
end
end MindFormal.GroupsWorld
