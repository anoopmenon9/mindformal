import MindFormal.Example.PageReductions.SmoothPresence
import MindFormal.Example.PageReductions.MemoryPrimitives
import MindFormal.Run.A617Judgment.TraceConvolution
set_option linter.style.header false

namespace MindFormal.CompanionNativeSupport.SingularBoundary
noncomputable section
open Set MeasureTheory
open scoped NNReal
open PageReductions
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev Coord := NativeBit.Coord 1

def delivery : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
  LinearMap.pi fun b ↦ if b = 0 then LinearMap.proj 0 else 0

def parameters : NativeBit.Parameters 1 where
  activity := ⟨100,1,1/10,by norm_num,by norm_num,by norm_num,by norm_num⟩
  β := 99/100
  focus := 1
  residue := 0
  gain := 1/100
  rate := 1
  saturated := true
  κ := delivery
  awareness := 1/5
  attention := 1/5
  action := (5/2)*(1-Real.exp (-1))
  outputs := fun _ ↦ true
  pause := fun _ ↦ 1/5
  noise := fun c ↦ match c with
    | .inr (.inr (.inl _)) => 1
    | _ => 1/100
  source := Memory.source
  β_pos := by norm_num
  β_lt_one := by norm_num
  focus_pos := by norm_num
  gain_pos := by norm_num
  rate_pos := by norm_num
  awareness_nonneg := by norm_num
  pause_pos := fun _ ↦ by norm_num
  noise_pos := by intro c; rcases c with c | (c | (c | c)) <;> norm_num
  κ_nonnegative := by
    intro u hu b
    simp only [delivery, LinearMap.pi_apply]
    split_ifs
    · simpa using hu 0
    · simp

/-- The source's exact class example, including ReLU and the C1 cubic
plateau. Both value rows have unit amplitude on the same original source. -/
def mind : EquationInstance 1 2 Unit Unit Coord :=
  {NativeBit.mind parameters with
    transform := positivePartTransform
    presence := SmoothPresence.presence}

theorem regular : PresenceIndependentRegularity mind.drift :=
  {NativeBit.regular parameters with
    transform := oneContent_primitives_lipschitz.1.locallyLipschitz
    presence := admitted_lipschitz_on_balls SmoothPresence.presence_lipschitz _}

theorem admitted : InstanceAdmission mind :=
  {NativeBit.admission parameters with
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
    presence_zero := SmoothPresence.presence_order.2.2}

def constantNoise : ConstantInstanceNoise mind :=
  ⟨NativeBit.matrix parameters,fun _ ↦ rfl⟩

/-- Every required scalar component amplitude is nonzero. -/
theorem component_noise_positive (z : InstanceArguments 1 2 Unit Unit) :
    0 < mind.amplitude z (.inr (.inl 0)) (.inr (.inl 0)) ∧
    0 < mind.amplitude z (.inl (0,0)) (.inl (0,0)) ∧
    ∀ b : Fin 2, 0 < mind.amplitude z (.inr (.inr (.inl (0,b,()))))
      (.inr (.inr (.inl (0,0,())))) := by
  norm_num [mind,NativeBit.mind,NativeBit.matrix,parameters,Memory.source]

/-- The nonzero scalar innovation rows cancel exactly in the decision
contrast: the joint value covariance is singular. -/
theorem contrast_noise_zero (z : InstanceArguments 1 2 Unit Unit) (j : Coord) :
    mind.amplitude z (.inr (.inr (.inl (0,0,())))) j -
      mind.amplitude z (.inr (.inr (.inl (0,1,())))) j = 0 := by
  fin_cases j <;> norm_num [mind,NativeBit.mind,NativeBit.matrix,parameters,Memory.source]

def start : PhysicalState 1 2 Unit Unit :=
  ⟨fun c ↦ match c with
    | .inr (.inr (.inr _)) => 3
    | _ => 0,
   by constructor <;> intros <;> norm_num [mindActivity,mindTrace]⟩

variable {Ω : Type*} [MeasurableSpace Ω]

def world (G : EquationGround Ω Coord) (m : ℝ) (hm : 0 ≤ m) : ConstructedWorld mind G where
  world := fun _ _ _ _ ↦ m
  causal := {
    joint := measurable_const
    history_progressive := fun _ ↦ measurable_const
    common_bound := .of_forall fun _ _ _ _ _ ↦ ⟨m,hm,fun _ _ ↦ by
      change ‖fun _ : Fin 1 ↦ m‖ ≤ m
      exact (pi_norm_le_iff_of_nonneg hm).mpr (fun _ ↦ by
        simpa only [Real.norm_eq_abs,abs_of_nonneg hm] using (le_rfl : m ≤ m))⟩ }
  nonnegative := fun _ _ _ _ _ _ ↦ hm
  off_sensed := by
    intro _ _ _ _ _ i hi
    have : False := hi (by simpa [mind,NativeBit.mind] using Fin.eq_zero i)
    exact this.elim

def experiment (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (m : ℝ) (hm : 0 ≤ m) : StateExperiment Ω 1 2 Unit Unit Coord where
  mind := mind
  admission := admitted
  ground := G
  completed := hG
  world := world G m hm
  start := ⟨fun _ ↦ start,measurable_const⟩
  start_sq := by let := G.probability; exact memLp_const _
  horizon := 1
  radius := 1
  radius_pos := by norm_num
  inputBound := ⟨m,hm⟩
  allow := fun _ _ ↦ 1
  allow_pos := fun _ _ _ ↦ by norm_num
  bound := fun _ ↦ 1
  bound_pos := fun _ ↦ by norm_num
  amp_bound := by
    intro c z _ _ _
    rcases c with c | (c | (c | c)) <;>
      norm_num [mind,NativeBit.mind,NativeBit.matrix,parameters,Memory.source]

end
end MindFormal.CompanionNativeSupport.SingularBoundary
