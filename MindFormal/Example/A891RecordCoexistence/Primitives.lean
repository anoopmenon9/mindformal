import MindFormal.Example.CompanionNativeSupport.SingularPrimitives
import MindFormal.Example.A617PaperConsumers.FormationFunctions

set_option linter.style.header false

namespace MindFormal.A891RecordCoexistence.Native
noncomputable section
open Set MeasureTheory PageReductions
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev Coord := NativeBit.Coord 1

/-- One content, two live signed value kinds, and a genuine surprise gain.
The common value source cancels in one contrast; each value row is nonzero.
The construction uses a finite timing record, not an ideal state record. -/
def parameters : NativeBit.Parameters 1 :=
  {CompanionNativeSupport.SingularBoundary.parameters with
    activity := ⟨1, 1, 1 / 10, by norm_num, by norm_num, by norm_num, by norm_num⟩
    action := 1
    noise := fun _ ↦ 1 / 1000
    noise_pos := fun _ ↦ by norm_num}

def mind : EquationInstance 1 2 Unit Unit Coord :=
  {NativeBit.mind parameters with
    transform := positivePartTransform
    presence := SmoothPresence.presence
    gain := A617PaperConsumers.Formation.gain 1}

theorem regular : PresenceIndependentRegularity mind.drift := by
  refine {NativeBit.regular parameters with
    transform := oneContent_primitives_lipschitz.1.locallyLipschitz
    presence := admitted_lipschitz_on_balls SmoothPresence.presence_lipschitz _
    gain := A617PaperConsumers.Formation.gain_regular 1
    gain_bound := ?_}
  refine ⟨2 / 100, by norm_num, fun z hz ↦ ?_⟩
  have h := A617PaperConsumers.Formation.gain_bounds (by norm_num : (0 : ℝ) ≤ 1) z hz
  change |A617PaperConsumers.Formation.gain 1 z| ≤ _
  rw [abs_of_pos (lt_of_lt_of_le (by norm_num) h.1)]
  linarith [h.2]

theorem admitted : InstanceAdmission mind := by
  refine {NativeBit.admission parameters with
    regular := regular
    presence_differentiable := fun r _ ↦
      (SmoothPresence.presence_deriv r).differentiableAt.differentiableWithinAt
    presence_derivative_lipschitz := SmoothPresence.derivative_regular
    transform_bounded_lipschitz :=
      admitted_lipschitz_on_balls oneContent_primitives_lipschitz.1 _
    transform_growth := primitiveGrowth_of_lipschitz oneContent_primitives_lipschitz.1 _
    presence_growth := SmoothPresence.presence_growth
    presence_nonnegative := SmoothPresence.presence_order.1
    presence_monotone := SmoothPresence.presence_order.2.1
    presence_zero := SmoothPresence.presence_order.2.2
    gain_positive := fun z hz ↦ lt_of_lt_of_le (by norm_num)
      (A617PaperConsumers.Formation.gain_bounds (by norm_num : (0 : ℝ) ≤ 1) z hz).1
    gain_monotone := A617PaperConsumers.Formation.gain_mono (by norm_num)}

def constantNoise : ConstantInstanceNoise mind :=
  ⟨NativeBit.matrix parameters, fun _ ↦ rfl⟩

theorem required_noise_positive (z : InstanceArguments 1 2 Unit Unit) :
    0 < mind.amplitude z (.inr (.inl 0)) (.inr (.inl 0)) ∧
    0 < mind.amplitude z (.inl (0, 0)) (.inl (0, 0)) ∧
    ∀ b : Fin 2, 0 < mind.amplitude z (.inr (.inr (.inl (0, b, ()))))
      (.inr (.inr (.inl (0, 0, ())))) := by
  norm_num [mind, NativeBit.mind, NativeBit.matrix, parameters,
    CompanionNativeSupport.SingularBoundary.parameters, Memory.source]

def start : PhysicalState 1 2 Unit Unit :=
  ⟨fun c ↦ match c with
    | .inr (.inl _) => 1
    | .inr (.inr (.inr _)) => 3
    | _ => 0,
   by constructor <;> intros <;> norm_num [mindActivity, mindTrace]⟩

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The finite source/reception setting chooses this bounded input. It
does not inspect future innovations or replace either native clock. -/
def world (G : EquationGround Ω Coord) (m : ℝ) (hm : 0 ≤ m) : ConstructedWorld mind G where
  world := fun _ _ _ _ ↦ m
  causal := {
    joint := measurable_const
    history_progressive := fun _ ↦ measurable_const
    common_bound := .of_forall fun _ _ _ _ _ ↦ ⟨m, hm, fun _ _ ↦ by
      change ‖fun _ : Fin 1 ↦ m‖ ≤ m
      exact (pi_norm_le_iff_of_nonneg hm).mpr (fun _ ↦ by
        simpa only [Real.norm_eq_abs, abs_of_nonneg hm] using (le_rfl : m ≤ m))⟩}
  nonnegative := fun _ _ _ _ _ _ ↦ hm
  off_sensed := by
    intro _ _ _ _ _ i hi
    exact (hi (Finset.mem_univ i)).elim

def experiment (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (m : ℝ) (hm : 0 ≤ m) : StateExperiment Ω 1 2 Unit Unit Coord where
  mind := mind
  admission := admitted
  ground := G
  completed := hG
  world := world G m hm
  start := ⟨fun _ ↦ start, measurable_const⟩
  start_sq := by let := G.probability; exact memLp_const _
  horizon := 1
  radius := 1
  radius_pos := by norm_num
  inputBound := ⟨m, hm⟩
  allow := fun _ _ ↦ 1
  allow_pos := fun _ _ _ ↦ by norm_num
  bound := fun _ ↦ 1 / 1000
  bound_pos := fun _ ↦ by norm_num
  amp_bound := by
    intro c z _ _ _
    rcases c with c | (c | (c | c)) <;>
      norm_num [mind, NativeBit.mind, NativeBit.matrix, parameters,
        CompanionNativeSupport.SingularBoundary.parameters, Memory.source]

end
end MindFormal.A891RecordCoexistence.Native
