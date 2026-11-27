import MindFormal.Example.PageReductions.NativeBitFamily
import MindFormal.Example.CompanionExchange.Primitives

set_option linter.style.header false

namespace MindFormal.CompanionExchange.MeanSupport
noncomputable section
open Set PageReductions
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev Coord := NativeBit.Coord 1

def valueIndex (d : Fin 2) : Coord := .inr (.inr (.inl (0,d,())))

def source (singular : Bool) (c : Coord) : Coord :=
  match c with
  | .inr (.inr (.inl _)) => if singular then valueIndex 0 else c
  | _ => c

def parameters (singular : Bool) : NativeBit.Parameters 1 where
  activity := ⟨1,1,1/10,by norm_num,by norm_num,by norm_num,by norm_num⟩
  β := 1/2
  focus := 1
  residue := 1
  gain := 1
  rate := 1
  saturated := true
  κ := 0
  awareness := 1/5
  attention := 3/10
  action := 1/2
  outputs := fun _ ↦ true
  pause := fun _ ↦ 1
  noise := fun _ ↦ 1
  source := source singular
  β_pos := by norm_num
  β_lt_one := by norm_num
  focus_pos := by norm_num
  gain_pos := by norm_num
  rate_pos := by norm_num
  awareness_nonneg := by norm_num
  pause_pos := fun _ ↦ by norm_num
  noise_pos := fun _ ↦ by norm_num
  κ_nonnegative := fun _ _ ↦ le_rfl

def score : C(NativeReadState 2 Unit, ℝ) :=
  RationalMind.readMap 1 (fun d _ ↦ if d = 0 then 1 else -1)

/-- The exact one-content primitives in 18.7: D=u+q, R=r,
c=r/(1+r), ReLU, equal positive learning rates, constant positive gain,
Y=x and O=x+v1-v2. The value rows use either separate private sources
or one shared private source, independent of every subsystem source. -/
def mind (singular : Bool) : EquationInstance 1 2 Unit Unit Coord :=
  { NativeBit.mind (parameters singular) with
    transform := positivePartTransform
    reads := { (NativeBit.mind (parameters singular)).reads with output := score } }

theorem admitted (singular : Bool) : InstanceAdmission (mind singular) := by
  have h := RationalMind.readMap_properties (1 : ℚ)
    (fun d : Fin 2 ↦ fun _ : Unit ↦ if d = 0 then (1 : ℚ) else -1) (by norm_num)
  exact { NativeBit.admission (parameters singular) with
    regular := { NativeBit.regular (parameters singular) with
      transform := oneContent_primitives_lipschitz.1.locallyLipschitz }
    transform_bounded_lipschitz := admitted_lipschitz_on_balls
      oneContent_primitives_lipschitz.1 _
    transform_growth := primitiveGrowth_of_lipschitz oneContent_primitives_lipschitz.1 _
    output_bounded_lipschitz := fun _ _ ↦ ⟨_, h.1.lipschitzOnWith⟩
    output_lipschitz := h.1.locallyLipschitz
    output_growth := h.2.1
    output_activity_monotone := h.2.2.1
    output_value_monotone := h.2.2.2 }

def constantNoise (singular : Bool) : ConstantInstanceNoise (mind singular) :=
  ⟨NativeBit.matrix (parameters singular), fun _ ↦ rfl⟩

theorem positive_subsystem_noise (singular : Bool) (z : InstanceArguments 1 2 Unit Unit) :
    (mind singular).amplitude z (.inr (.inl 0)) (.inr (.inl 0)) = 1 ∧
      (mind singular).amplitude z (.inl (0,0)) (.inl (0,0)) = 1 := by
  simp [mind, NativeBit.mind, NativeBit.matrix, parameters, source]

theorem value_loading (singular : Bool) (z : InstanceArguments 1 2 Unit Unit)
    (d : Fin 2) (j : Coord) :
    (mind singular).amplitude z (valueIndex d) j =
      if j = valueIndex (if singular then 0 else d) then 1 else 0 := by
  cases singular <;> simp [mind, NativeBit.mind, NativeBit.matrix, parameters, source, valueIndex]

theorem equal_learning (singular : Bool) : (mind singular).η = fun _ ↦ 1 := rfl

theorem zero_delivery (singular : Bool) (u) : (mind singular).delivery u = 0 := rfl

def start : PhysicalState 1 2 Unit Unit :=
  ⟨0, by constructor <;> intros <;> exact le_rfl⟩

end
end MindFormal.CompanionExchange.MeanSupport
