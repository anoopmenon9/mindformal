import MindFormal.Chapters.Ch06.A761WidthSharpness.Mind
import MindFormal.Run.A630TwoRaces.Prepared
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! The native run of an (SE21) member on any original ground, from a complete
entering condition: a physical state, the attention clock's entering release and the
residual length of an entering focus pulse on the cue `j`. The world holds the constant
input one on the sought content and zero on both cues, whatever the actions. -/
namespace MindFormal.A761WidthSharpness
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal

/-- The constant world input: one on the sought content `i = 2`, zero on both cues. -/
def input : Fin 3 → ℝ := fun k ↦ if k = 2 then 1 else 0

theorem input_nonneg : 0 ≤ input := fun k ↦ by unfold input; split_ifs <;> norm_num

theorem input_norm : ‖input‖ ≤ ((1 : ℕ) : ℝ≥0) := by
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun k ↦ ?_
  unfold input
  split_ifs <;> norm_num

/-- The complete entering condition: a physical state, the attention clock's entering
release, and the residual entering focus pulse on the cue `j`. -/
structure Entry where
  start : PhysicalState 3 2 Unit Unit
  release : ℝ≥0
  pulse : ℝ≥0

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ}

/-- The constant world, which ignores every action. -/
def world (m χ ς : ℝ) : PrimitiveWorld μ ℱ (fun _ : Unit ↦ (mind m χ ς).sensed) where
  emit _ _ _ _ := input
  joint := measurable_const
  progressive _ := measurable_const
  common_bound := .of_forall fun _ _ _ ↦
    ⟨1, zero_le_one, fun _ _ ↦ (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by
      simpa using input_norm⟩
  nonnegative _ _ _ _ := input_nonneg
  off_sensed _ _ _ _ i hi := by
    have h2 : i ≠ 2 := fun h ↦ hi (h ▸ (Finset.mem_singleton_self (2 : Fin 3) :
      (2 : Fin 3) ∈ (mind m χ ς).sensed))
    simp [input, h2]

/-- The member with its entering condition and world, as a primitive native group. -/
def group {m χ ς : ℝ} (hm : 0 < m) (hχ : 0 < χ) (hς : 0 < ς) (e : Entry) :
    PrimitiveGroup μ ℱ Unit (fun _ ↦ 3) (fun _ ↦ 2) (fun _ ↦ Unit) (fun _ ↦ Unit) Coord where
  member _ := mind m χ ς
  admission _ := hsAdmissionOfConstant (mind_admission hm hχ hς) ⟨noiseMatrix χ ς, fun _ ↦ rfl⟩
  start _ _ := e.start.val
  start_measurable _ := stronglyMeasurable_const
  start_physical _ := .of_forall fun _ ↦ e.start.property
  release _ _ c := if c then e.release else 0
  release_measurable _ := measurable_const
  pulseRemaining _ _ k := if k = 0 then e.pulse else 0
  pulse_measurable _ := measurable_const
  world := world m χ ς

variable [ℱ.IsRightContinuous] {B : Coord → ℝ≥0 → Ω → ℝ} (hB : BrownianFiltration μ ℱ B)
  (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)

def continuation {m χ ς : ℝ} (hm : 0 < m) (hχ : 0 < χ) (hς : 0 < ς) (e : Entry) :
    PrimitiveGroup.NativeContinuation (group (μ := μ) (ℱ := ℱ) hm hχ hς e) hB :=
  Classical.choice ((group hm hχ hς e).exists_native_continuation hB hnull)

def regulator {m χ ς : ℝ} (hm : 0 < m) (hχ : 0 < χ) (hς : 0 < ς) (e : Entry) :
    (continuation hB hnull hm hχ hς e).Regulator :=
  Classical.choice ((continuation hB hnull hm hχ hς e).exists_regulator hnull)

/-- The complete native experiment of the member from the entering condition `e`, on the
ground's own finitely many Brownian sources: every writer, value, trace, the pool and both
native clocks move; activity alone is reflected at zero. -/
def experiment {m χ ς : ℝ} (hm : 0 < m) (hχ : 0 < χ) (hς : 0 < ς) (e : Entry) :
    CompleteExperiment (A := Unit) (N := fun _ ↦ 3) (n := fun _ ↦ 2) (V := fun _ ↦ Unit)
      (Λ := fun _ ↦ Unit) hB :=
  A617Judgment.PreparedNative.complete (regulator hB hnull hm hχ hς e) ⌈‖e.start.val‖⌉₊ 1
    (fun _ ↦ rfl) (fun _ _ ↦ input_norm)

variable {m χ ς : ℝ} (hm : 0 < m) (hχ : 0 < χ) (hς : 0 < ς) (e : Entry)

theorem experiment_member : (experiment hB hnull hm hχ hς e).observed.member () = mind m χ ς :=
  rfl

theorem experiment_input (t : ℝ≥0) (ω : Ω) :
    (experiment hB hnull hm hχ hς e).observed.input t ω () = input := rfl

theorem experiment_release (ω : Ω) (c : Bool) :
    (experiment hB hnull hm hχ hς e).observed.release () ω c = if c then e.release else 0 := rfl

theorem experiment_pulse (ω : Ω) (k : Fin 3) :
    (experiment hB hnull hm hχ hς e).observed.pulseRemaining () ω k =
      if k = 0 then e.pulse else 0 := rfl

theorem experiment_initial :
    ∀ᵐ ω ∂μ, (experiment hB hnull hm hχ hς e).observed.path () 0 ω = e.start.val :=
  (continuation hB hnull hm hχ hς e).initial.mono fun _ h ↦ h ()

theorem experiment_floor :
    CountableContinuationRepair.OrdinaryFloor (experiment hB hnull hm hχ hς e) () := by
  refine ⟨fun _ ↦ rfl, ?_, fun _ ↦ rfl⟩
  intro c hc
  change (if mindFloor c then some 0 else none) = none
  rw [hc]
  rfl

end
end MindFormal.A761WidthSharpness
