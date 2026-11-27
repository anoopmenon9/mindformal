import MindFormal.Example.CompanionTransactions.KernelWitness.Primitives
import MindFormal.Run.CompanionTransactions.StateSymmetries
import MindFormal.Run.NativeHeldFocus

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.CompanionTransactions.ZeroSurprise
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
open KernelWitness (Parameters Coord State)
attribute [local instance] Classical.decEq Classical.propDecidable

/-- Opposite value loadings across the two contents; the three independent
original scalar sources still load every activity, relation and value row.
Only traces have zero rows, as required by D4. -/
def matrix (P : Parameters) (c : Coord) (j : Fin 3) : ℝ :=
  match c with
  | .inr (.inr (.inl (i,_,_))) =>
      (if i = 0 then 1 else -1) * (if j = 2 then P.valueNoise else 0)
  | _ => KernelWitness.matrix P c j

def mind (P : Parameters) : EquationInstance 2 2 Unit Unit (Fin 3) :=
  { KernelWitness.mind P with amplitude := fun _ ↦ matrix P }

theorem admission (P : Parameters) : InstanceAdmission (mind P) := by
  refine { KernelWitness.admission P with
    amplitude_lipschitz := fun _ _ ↦ ⟨0,(LipschitzWith.const _).lipschitzOnWith⟩
    amplitude_growth := primitiveGrowth_of_lipschitz (LipschitzWith.const _) _
    value_noise_present := ?_ }
  intro z hz i t hn
  have he := congrFun (congrFun hn 0) 2
  change (if i = 0 then (1:ℝ) else -1) * P.valueNoise = 0 at he
  split_ifs at he <;> norm_num [P.valueNoise_pos.ne'] at he

def constantNoise (P : Parameters) : ConstantInstanceNoise (mind P) :=
  ⟨matrix P,fun _ ↦ rfl⟩

def startValue : State
  | .inr (.inr (.inr _)) => 1
  | _ => 0

def start : PhysicalState 2 2 Unit Unit :=
  ⟨startValue,⟨fun _ ↦ le_rfl,fun _ _ ↦ zero_le_one⟩⟩

variable {Ω : Type*} [MeasurableSpace Ω]

def world (P : Parameters) (G : EquationGround Ω (Fin 3)) : ConstructedWorld (mind P) G where
  world := fun _ _ _ ↦ 0
  causal := {
    joint := measurable_const
    history_progressive := fun _ ↦ measurable_const
    common_bound := .of_forall fun _ _ _ _ _ ↦
      ⟨0,le_rfl,fun _ _ ↦ by simp [strictPastInput]⟩ }
  nonnegative := fun _ _ _ _ _ ↦ le_rfl
  off_sensed := fun _ _ _ _ _ _ _ ↦ rfl

def data (P : Parameters) (G : EquationGround Ω (Fin 3)) (hG : CompletedEquationGround G) :
    ConstantAmplitudeData Ω 2 2 Unit Unit (Fin 3) :=
  admittedConstantData (mind P) (admission P) (constantNoise P) G hG (world P G)
    ⟨fun _ ↦ start,measurable_const⟩

def global (P : Parameters) (G : EquationGround Ω (Fin 3))
    (hG : CompletedEquationGround G) (ω : Ω) : PhysicalGlobalData 2 2 Unit Unit :=
  (data P G hG).toPhysicalNoiseData.globalData ω

theorem global_start (P : Parameters) (G : EquationGround Ω (Fin 3))
    (hG : CompletedEquationGround G) (ω : Ω) :
    (global P G hG ω).state 0 = startValue := by
  rw [physicalGlobal_state_zero]
  rfl

theorem driver_coordinates (P : Parameters) (G : EquationGround Ω (Fin 3))
    (t : ℝ≥0) (ω : Ω) (c : Coord) :
    ((constantNoise P).noise G).driver.path t ω c =
      match c with
      | .inl _ => P.relationNoise * G.brownian 1 t ω
      | .inr (.inl _) => P.activityNoise * G.brownian 0 t ω
      | .inr (.inr (.inl (i,_,_))) =>
          (if i = 0 then 1 else -1) * P.valueNoise * G.brownian 2 t ω
      | .inr (.inr (.inr _)) => 0 := by
  rcases c with ⟨i,j⟩ | (i | (⟨i,b,a⟩ | ⟨i,l⟩)) <;>
    simp [ConstantNoise.driver,constantLoading,ConstantInstanceNoise.noise,
      constantNoise,matrix,KernelWitness.matrix,Fin.sum_univ_succ]

theorem ae_fields (P : Parameters) (G : EquationGround Ω (Fin 3))
    (hG : CompletedEquationGround G) :
    ∀ᵐ ω ∂G.μ,
      (∀ t, (global P G hG ω).driver t = ((constantNoise P).noise G).driver.path t ω) ∧
      (∀ t h, (global P G hG ω).read t h = 0) := by
  filter_upwards [physicalBrownian_global_identification
    (data P G hG).toPhysicalNoiseData] with ω hω
  exact ⟨hω.1,hω.2.1⟩

theorem pulse_zero (P : Parameters) (G : EquationGround Ω (Fin 3))
    (hG : CompletedEquationGround G) (ω : Ω) (t : ℝ) :
    (global P G hG ω).pulse t = 0 := by
  apply native_schedule_quiet_pulse _ _ t
  apply native_schedule_quiet
  intro s _ _ i
  change min (_-1) ((0 : ℝ)-1) < 0
  exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)

end
end MindFormal.CompanionTransactions.ZeroSurprise
