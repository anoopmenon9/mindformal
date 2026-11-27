import MindFormal.Example.A695LearningValue.ValueWorld
import MindFormal.Example.A695LearningValue.ValueRows
import MindFormal.Run.A678NativeEncounter.Prepared
import MindFormal.Run.A678NativeEncounter.Sharp
import MindFormal.Run.A595Trade.Construction

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695LearningValue.ValueDelay
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ}

def group {epsilon : ℝ} (he : 0 < epsilon) :
    PrimitiveGroup μ ℱ (Fin 2) (fun _ ↦ 4) (fun _ ↦ 2) (fun _ ↦ Unit) (fun _ ↦ Unit)
      GroupSources where
  member a := mind a epsilon
  admission a := hsAdmissionOfConstant (admitted a he) (constantNoise a epsilon)
  start := fun _ _ ↦ start
  start_measurable := fun _ ↦ stronglyMeasurable_const
  start_physical := fun _ ↦ .of_forall fun _ ↦ start_physical
  release := fun _ _ _ ↦ 0
  release_measurable := fun _ ↦ measurable_const
  pulseRemaining := fun _ _ _ ↦ 0
  pulse_measurable := fun _ ↦ measurable_const
  world := world μ ℱ

variable {epsilon : ℝ} {he : 0 < epsilon}
    {B : GroupSources → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
    {r : PrimitiveGroup.NativeContinuation (group (μ := μ) (ℱ := ℱ) he) hB}

theorem actual_stream (t H : ℝ≥0) (ht : t ≤ H) (ω : Ω) :
    r.rawInput t ω = word t (fun a ↦ actionPast t (r.records H ω a false).val) := by
  simpa only [group, world, PrimitiveWorld.read, id_eq] using r.rawInput_horizon ht ω

theorem input_bound (t : ℝ≥0) (ω : Ω) (a : Fin 2) (i : Fin 4) :
    r.rawInput t ω a i ≤ 2 := by
  rw [actual_stream t t le_rfl ω]
  exact (word_bounds t _ a i).2

theorem start_norm : ‖start‖ = 1 := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    rintro (ij | (i | (⟨i, b, t⟩ | ⟨i, l⟩))) <;> norm_num [start]
  · have hh := norm_le_pi_norm start (.inr (.inr (.inr (0, ()))))
    simpa only [start, Real.norm_eq_abs, abs_one] using hh

omit mΩ in
theorem start_level : startLevel (fun _ : Ω ↦ start) = fun _ ↦ 1 := by
  funext ω
  apply (Nat.ceil_eq_iff (by decide : 1 ≠ 0)).mpr
  norm_num [start_norm]

variable [ℱ.IsRightContinuous]

def complete (L : r.Regulator) :
    CompleteExperiment (A := Fin 2) (N := fun _ ↦ 4) (n := fun _ ↦ 2)
      (V := fun _ ↦ Unit) (Λ := fun _ ↦ Unit) hB :=
  A678NativeEncounter.Prepared.complete L (fun _ ↦ 1) 2
    (fun _ ω ↦ congrFun (start_level (Ω := Ω)) ω)
    (by
      intro t ω a
      apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
      intro i
      rw [Real.norm_eq_abs, abs_of_nonneg (r.rawInput_nonnegative t ω a i)]
      exact input_bound t ω a i)

theorem floor_only (L : r.Regulator) : A674GeneralNoise.FloorOnly (complete L) := by
  constructor
  · intro a i; rfl
  · intro a c; rfl
  · intro a i j; rfl
  · intro a i b v; rfl

/-- Existence from primitive data and the installed native group
constructor; no successful event or value curve is supplied. -/
theorem native_exists (he : 0 < epsilon) (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) :
    ∃ r : PrimitiveGroup.NativeContinuation (group he) hB, Nonempty r.Regulator :=
  A595Trade.tradeGroup_native_exists hB hnull (group he)

end
end MindFormal.A695LearningValue.ValueDelay
