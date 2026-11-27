import MindFormal.Example.A891RecordCoexistence.Primitives
import MindFormal.Tools.A891RecordCoexistence.Timing
import MindFormal.Tools.CompanionSharedEvidence.ReportMargins
import MindFormal.Run.A678NativeEncounter.Prepared
import MindFormal.Run.A674GeneralNoise.Contract

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A891RecordCoexistence.Native
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CompanionSharedEvidence
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

/-- Two receivers and a source port, all admitted native minds. The
source is retained in the joint instrument but hidden by each private
record partition. It is decoded from its native act just like a report. -/
def label (x : BinaryReception.World) (a : Fin 3) : Bool :=
  if a = 0 then x.2.1 else if a = 1 then x.2.2 else x.1

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  (μ : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
  (received : Ω → BinaryReception.World) (hr : Measurable[ℱ 0] received)

def programWorld : PrimitiveWorld μ ℱ (fun _ : Fin 3 ↦ mind.sensed) where
  emit := fun _ _ ω a _ ↦ Timing.level (label (received ω) a)
  joint := (measurable_of_countable (fun x : BinaryReception.World ↦
    fun (a : Fin 3) (_ : Fin 1) ↦ Timing.level (label x a))).comp
      ((hr.mono (ℱ.le 0) le_rfl).comp measurable_snd.snd)
  progressive H :=
    (measurable_of_countable (fun x : BinaryReception.World ↦
      fun (a : Fin 3) (_ : Fin 1) ↦ Timing.level (label x a))).comp
        ((hr.mono (ℱ.mono zero_le) le_rfl).comp measurable_snd.snd)
  common_bound := .of_forall fun ω _ _ ↦ ⟨4, by norm_num, fun _ _ ↦ by
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 4)).mpr
    intro a
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 4)).mpr
    intro _
    rw [Real.norm_eq_abs, abs_of_pos (Timing.level_bounds _).1]
    exact (Timing.level_bounds _).2⟩
  nonnegative := fun _ _ ω a _ ↦ (Timing.level_bounds (label (received ω) a)).1.le
  off_sensed := fun _ _ _ _ i hi ↦ (hi (Finset.mem_univ i)).elim

def program : PrimitiveGroup μ ℱ (Fin 3) (fun _ ↦ 1) (fun _ ↦ 2)
    (fun _ ↦ Unit) (fun _ ↦ Unit) Coord where
  member := fun _ ↦ mind
  admission := fun _ ↦ hsAdmissionOfConstant admitted constantNoise
  start := fun _ _ ↦ start.val
  start_measurable := fun _ ↦ stronglyMeasurable_const
  start_physical := fun _ ↦ .of_forall fun _ ↦ start.property
  release := fun _ _ _ ↦ 0
  release_measurable := fun _ ↦ measurable_const
  pulseRemaining := fun _ _ _ ↦ 0
  pulse_measurable := fun _ ↦ measurable_const
  world := programWorld μ ℱ received hr

variable {μ ℱ} [IsProbabilityMeasure μ]
  {B : Coord → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {received hr}
  {r : PrimitiveGroup.NativeContinuation (program μ ℱ received hr) hB}

theorem program_input (t : ℝ≥0) (ω : Ω) (a : Fin 3) (i : Fin 1) :
    r.rawInput t ω a i = Timing.level (label (received ω) a) := by
  rw [r.rawInput_horizon (H := t) le_rfl ω]
  rfl

theorem program_input_bound (t : ℝ≥0) (ω : Ω) (a : Fin 3) :
    ‖r.rawInput t ω a‖ ≤ (4:ℝ≥0) := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 4)).mpr
  intro i
  rw [program_input, Real.norm_eq_abs, abs_of_pos (Timing.level_bounds _).1]
  exact (Timing.level_bounds _).2

variable [ℱ.IsRightContinuous]

def completeProgram (L : r.Regulator) :
    CompleteExperiment (A := Fin 3) (N := fun _ ↦ 1) (n := fun _ ↦ 2)
      (V := fun _ ↦ Unit) (Λ := fun _ ↦ Unit) hB :=
  A678NativeEncounter.Prepared.complete L (fun _ ↦ ⌈‖start.val‖⌉₊) 4
    (fun _ _ ↦ rfl) (fun t ω a ↦ program_input_bound (r := r) t ω a)

theorem program_floor (L : r.Regulator) : A674GeneralNoise.FloorOnly (completeProgram L) :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩

/-- All paths, both native clock histories, reflected activities and full
II/III/D4 equations are constructed before a report is decoded. Only the
fair source/reception primitives and the original Brownian ground are given. -/
theorem program_exists (received : Ω → BinaryReception.World)
    (hr : Measurable[ℱ 0] received) (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) :
    ∃ r : PrimitiveGroup.NativeContinuation (program μ ℱ received hr) hB,
      Nonempty r.Regulator := by
  obtain ⟨r⟩ := (program μ ℱ received hr).exists_native_continuation hB hnull
  exact ⟨r, r.exists_regulator hnull⟩

end
end MindFormal.A891RecordCoexistence.Native
