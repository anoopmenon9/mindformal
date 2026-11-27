import MindFormal.Run.A617Judgment.PreparedNative
import MindFormal.Run.CountableContinuationRepair.SharpNative
set_option linter.style.header false

namespace MindFormal.A630TwoRaces
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal

variable {Ω V Λ J : Type*} [mΩ : MeasurableSpace Ω]
  {N n : ℕ} [Fintype V] [Fintype Λ] [Fintype J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

/-- Primitive deterministic receipt data for one full admitted mind. The
world is causal because it may ignore, but never inspect future, records.
The data contain no solution, native schedule, enclosure or winner. -/
structure Prepared (I : EquationInstance N n V Λ J) where
  admission : InstanceAdmission I
  noise : ConstantInstanceNoise I
  start : PhysicalState N n V Λ
  input : ℝ≥0 → Fin N → ℝ
  measurable : Measurable input
  bound : ℕ
  bounded : ∀ t, ‖input t‖ ≤ (bound : ℝ≥0)
  nonnegative : ∀ t, 0 ≤ input t
  off_sensed : ∀ t i, i ∉ I.sensed → input t i = 0

namespace Prepared
variable {I : EquationInstance N n V Λ J} (D : Prepared I)

def world : PrimitiveWorld μ ℱ (fun _ : Unit ↦ I.sensed) where
  emit t _ _ _ := D.input t
  joint := by
    exact Measurable.of_eval (fun _ ↦ D.measurable.comp measurable_fst)
  progressive t := by
    let : MeasurableSpace Ω := ℱ t
    exact Measurable.of_eval (fun _ ↦
      D.measurable.comp (measurable_subtype_coe.comp measurable_fst))
  common_bound := .of_forall fun _ _ _ ↦
    ⟨D.bound, Nat.cast_nonneg _, fun t _ ↦ by
      exact (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).mpr fun _ ↦ D.bounded t⟩
  nonnegative t _ _ _ := D.nonnegative t
  off_sensed t _ _ _ i hi := D.off_sensed t i hi

def group : PrimitiveGroup μ ℱ Unit (fun _ ↦ N) (fun _ ↦ n)
    (fun _ ↦ V) (fun _ ↦ Λ) J where
  member _ := I
  admission _ := hsAdmissionOfConstant D.admission D.noise
  start _ _ := D.start.val
  start_measurable _ := stronglyMeasurable_const
  start_physical _ := .of_forall fun _ ↦ D.start.property
  release _ _ _ := 0
  release_measurable _ := measurable_const
  pulseRemaining _ _ _ := 0
  pulse_measurable _ := measurable_const
  world := D.world

variable [ℱ.IsRightContinuous] (hB : BrownianFiltration μ ℱ B)
  (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)

def continuation : PrimitiveGroup.NativeContinuation D.group hB :=
  Classical.choice (D.group.exists_native_continuation hB hnull)

def regulator : (D.continuation hB hnull).Regulator :=
  Classical.choice ((D.continuation hB hnull).exists_regulator hnull)

def experiment : CompleteExperiment (A := Unit) (N := fun _ ↦ N)
    (n := fun _ ↦ n) (V := fun _ ↦ V) (Λ := fun _ ↦ Λ) hB :=
  A617Judgment.PreparedNative.complete (D.regulator hB hnull) ⌈‖D.start.val‖⌉₊ D.bound
    (fun _ ↦ rfl) (fun t _ ↦ D.bounded t)

theorem input_eq (t : ℝ≥0) (ω : Ω) :
    (D.experiment hB hnull).observed.input t ω () = D.input t := rfl

theorem initial : ∀ᵐ ω ∂μ, (D.experiment hB hnull).observed.path () 0 ω = D.start.val :=
  (D.continuation hB hnull).initial.mono fun _ h ↦ h ()

theorem floor : CountableContinuationRepair.OrdinaryFloor (D.experiment hB hnull) () := by
  refine ⟨fun _ ↦ rfl, ?_, fun _ ↦ rfl⟩
  intro c hc
  change (if mindFloor c then some 0 else none) = none
  rw [hc]
  rfl

end Prepared
end
end MindFormal.A630TwoRaces
