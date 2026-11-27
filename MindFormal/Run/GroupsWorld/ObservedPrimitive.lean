import MindFormal.Run.GroupsWorld.NativeRegulator
import MindFormal.Run.GroupsWorld.CompleteNative
set_option linter.style.header false
set_option maxSynthPendingDepth 8

/-! The primitive solution and the separately specified complete experiment
share their actual-path record interface. No record identity is primitive data. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
open ItoFiltration

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

namespace PrimitiveGroup.NativeContinuation
variable {G : PrimitiveGroup μ ℱ A N n V Λ J}
  {r : NativeContinuation G hB}

def Regulator.observed (L : r.Regulator) : ObservedContinuation μ ℱ A N n V Λ J where
  member := G.member
  pause_positive a := (G.admission a).pause_positive
  release := G.release
  release_measurable := G.release_measurable
  pulseRemaining := G.pulseRemaining
  pulse_measurable := G.pulse_measurable
  path := r.path
  adapted := r.adapted
  continuous := r.continuous
  physical := r.physical
  push a := (L.normal a).path
  push_adapted a := (L.normal a).adapted
  push_continuous a := (L.normal a).continuous
  input := r.rawInput
  input_progressive := r.rawInput_progressive
  input_locallyBounded := r.rawInput_locallyBounded
  input_nonnegative := r.rawInput_nonnegative
  input_sensed := r.rawInput_off_sensed

theorem Regulator.records_identify (L : r.Regulator) (H : ℝ≥0) (ω : Ω) (a : A) :
    L.observed.records H ω a = r.records H ω a := rfl

def Regulator.causalReceipts (L : r.Regulator) : L.observed.CausalReceipts where
  emit := G.world.emit
  progressive := G.world.progressive
  actual t ω := r.rawInput_horizon (Nat.le_ceil t) ω

end PrimitiveGroup.NativeContinuation

/-- The two literal routes to a native experiment. The primitive constructor
takes constructed solver outputs. The complete constructor takes the given
well-posed native equations and actual causal world, without solver bounds. -/
inductive NativeExperiment (hB : BrownianFiltration μ ℱ B) where
  | primitive (G : PrimitiveGroup μ ℱ A N n V Λ J)
      (run : PrimitiveGroup.NativeContinuation G hB) (push : run.Regulator)
  | complete (experiment : CompleteExperiment (A := A) (N := N) (n := n)
      (V := V) (Λ := Λ) hB)

namespace NativeExperiment
variable (E : NativeExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

def observed : ObservedContinuation μ ℱ A N n V Λ J :=
  match E with
  | .primitive _ _ L => L.observed
  | .complete E => E.observed

def admitted (a : A) : HSInstanceAdmission (E.observed.member a) := by
  cases E with
  | primitive G _ _ => exact G.admission a
  | complete E => exact E.admitted a

def receipts : E.observed.CausalReceipts :=
  match E with
  | .primitive _ _ L => L.causalReceipts
  | .complete E => E.receipts

theorem primitive_exists [ℱ.IsRightContinuous] (G : PrimitiveGroup μ ℱ A N n V Λ J)
    (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) :
    Nonempty (NativeExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB) := by
  obtain ⟨r⟩ := PrimitiveGroup.exists_native_continuation G hB hnull
  obtain ⟨L⟩ := r.exists_regulator hnull
  exact ⟨.primitive G r L⟩

end NativeExperiment
end
end MindFormal.GroupsWorld
