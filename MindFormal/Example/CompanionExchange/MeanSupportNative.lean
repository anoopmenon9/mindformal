import MindFormal.Example.CompanionExchange.MeanSupportPrimitives
import MindFormal.Example.CompanionExchange.Native
import MindFormal.Run.A678NativeEncounter.Sharp

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.CompanionExchange.MeanSupport
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair
open scoped NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ}

/-- The zero world ignores every action, but both native clocks remain
part of the constructed global experiment. -/
def group (singular : Bool) :
    PrimitiveGroup μ ℱ Unit (fun _ ↦ 1) (fun _ ↦ 2)
      (fun _ ↦ Unit) (fun _ ↦ Unit) Coord where
  member _ := mind singular
  admission _ := hsAdmissionOfConstant (admitted singular) (constantNoise singular)
  start := fun _ _ ↦ start.val
  start_measurable := fun _ ↦ stronglyMeasurable_const
  start_physical := fun _ ↦ .of_forall fun _ ↦ start.property
  release := fun _ _ _ ↦ 0
  release_measurable := fun _ ↦ measurable_const
  pulseRemaining := fun _ _ _ ↦ 0
  pulse_measurable := fun _ ↦ measurable_const
  world := A695GamesRoles.causalWorld μ ℱ (fun _ _ ↦ 0) measurable_const
    0 le_rfl (fun _ _ ↦ by simp) (fun _ _ _ _ ↦ le_rfl)

variable [ℱ.IsRightContinuous]
  {singular : Bool} {B : Coord → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {r : PrimitiveGroup.NativeContinuation (group singular) hB}

theorem global_exists (singular : Bool) (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) :
    ∃ r : PrimitiveGroup.NativeContinuation (group singular) hB,
      Nonempty r.Regulator := by
  obtain ⟨r⟩ := (group singular).exists_native_continuation hB hnull
  exact ⟨r,r.exists_regulator hnull⟩

omit [ℱ.IsRightContinuous] in
theorem native_input_zero (t : ℝ≥0) (ω : Ω) : r.rawInput t ω = 0 := by
  simpa only [group, A695GamesRoles.causalWorld, PrimitiveWorld.read] using
    r.rawInput_horizon (H := t) le_rfl ω

def complete (L : r.Regulator) :
    CompleteExperiment (A := Unit) (N := fun _ ↦ 1) (n := fun _ ↦ 2)
      (V := fun _ ↦ Unit) (Λ := fun _ ↦ Unit) hB :=
  A678NativeEncounter.Prepared.complete L (fun _ ↦ 0) 0
    (fun _ _ ↦ by simp [group, start, startLevel])
    (fun t ω _ ↦ by rw [native_input_zero]; simp)

theorem floor_only (L : r.Regulator) : A674GeneralNoise.FloorOnly (complete L) :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩

/-- A native full-III sample is obtained from the installed ordinary
floor equations, before any Gaussian or support conclusion is used. -/
theorem native_sharp (L : r.Regulator) : ∀ᵐ ω ∂μ,
    ∃ P : SharpPath 1 2 Unit Unit,
      P.data = (mind singular).drift ∧
      (∀ t, P.state t = r.path () t.toNNReal ω) ∧
      (∀ t, P.input t = 0) ∧
      P.state 0 = start.val := by
  filter_upwards [A678NativeEncounter.sharp_path (complete L) () (floor_only L), r.initial]
    with ω h h0
  obtain ⟨P,hd,hs,hu,_,_⟩ := h
  refine ⟨P,hd,hs,?_,?_⟩
  · intro t
    rw [hu]
    change r.rawInput t.toNNReal ω () = 0
    rw [native_input_zero]
    rfl
  · rw [hs,Real.toNNReal_zero]
    exact h0 ()

end
end MindFormal.CompanionExchange.MeanSupport
