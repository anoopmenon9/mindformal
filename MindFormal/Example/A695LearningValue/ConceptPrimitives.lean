import MindFormal.Example.A695LearningValue.ConceptFunctions
import MindFormal.Example.A630GameLearning.Primitives
import MindFormal.Run.GroupsWorld.FiniteAdmission
import MindFormal.Equations.ProjectedWriter

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695LearningValue.Concept
noncomputable section
open Set
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev Coord := CoordinateIndex (Fin 4) 2 Unit Unit
abbrev State := MindState (Fin 4) 2 Unit Unit
abbrev Sources := A630GameLearning.Source.Sources

def data : RationalMind 4 2 Unit Unit Sources :=
  {A630GameLearning.Source.data with
    ν := 1
    σ := 1
    g := 1 / 10
    η := fun b ↦ if b = 0 then 1 else 2
    residue := fun _ ↦ 0
    presence := fun _ ↦ 1
    delivery := fun b i ↦ if b = 0 then (if i = 2 then 1 else 0) else (if i = 3 then 1 else 0)
    attentionActivity := 1
    attentionValue := fun b _ ↦ if b = 0 then 1 / 100 else -(1 / 100)
    outputActivity := 1
    outputValue := fun b _ ↦ if b = 0 then 1 / 100 else -(1 / 50)
    awarenessBar := 1 / 10
    attentionBar := 1 / 2
    actionBar := 1 / 2
    pause := fun c ↦ if c then 1 else 2}

theorem data_admitted : data.Admissible := by decide +kernel

/-- CC9's exact positive additive-loading instance. The gain equals
1 + 2 s/(1+s), and the drive and residue are its printed functions. -/
def mind (noise : ℝ) : EquationInstance 4 2 Unit Unit Sources :=
  A595Carried.Source.withGain
    (withResidue (withDrive (data.toInstance data_admitted noise) (1 / 100)) (1 / 100)) (-1) 2

theorem admitted {noise : ℝ} (hn : 0 < noise) : InstanceAdmission (mind noise) :=
  withGain_admitted _
    (withResidue_admitted _
      (withDrive_admitted _ (data.admission data_admitted hn) (by norm_num))
      (by norm_num)) (by norm_num) (by norm_num)

def constantNoise (noise : ℝ) : ConstantInstanceNoise (mind noise) :=
  ⟨fun c j ↦ noise * data.loading c j, fun _ ↦ rfl⟩

def nativeData : MindDriftData (Fin 4) 2 Unit Unit := (mind 1).drift

theorem mind_drift (noise : ℝ) : (mind noise).drift = nativeData := rfl

theorem native_presence (r : Unit → ℝ) : nativeData.presence r = r () := by
  simp [nativeData, mind, A595Carried.Source.withGain, withDrive, withResidue,
    data, RationalMind.toInstance, EquationInstance.drift]

theorem native_presence_derivative (r : Unit → ℝ) (hr : 0 ≤ r) :
    nativeData.presenceDerivative r () = 1 := by
  have hh := data.presenceDerivative_eq data_admitted r hr ()
  change (data.drift data_admitted).presenceDerivative r () = 1
  simpa only [data, Rat.cast_one] using hh

theorem native_reward (u : Fin 4 → ℝ) (b : Fin 2) :
    nativeData.reward u b = if b = 0 then u 2 else u 3 := by
  change (∑ i : {i // i ∈ data.primary}, (data.delivery b i : ℝ) * u i) = _
  rw [← Finset.sum_subtype data.primary (fun _ ↦ Iff.rfl)
    (fun j : Fin 4 ↦ (data.delivery b j : ℝ) * u j)]
  fin_cases b <;> norm_num [data, A630GameLearning.Source.data]

theorem native_gain (z : Unit → Fin 2 → ℝ) :
    nativeData.gain z = 1 + 2 * (∑ t, ∑ b, z t b) / (1 + ∑ t, ∑ b, z t b) := by
  simp only [nativeData, mind, A595Carried.Source.withGain, EquationInstance.drift,
    PageFamily.gain, Saturation.ratio, Fintype.sum_unique, Fin.sum_univ_two]
  ring

theorem native_drive (u q : ℝ) (v : Values) :
    nativeData.drive u q v = drive (1 / 100) u q v := rfl

theorem native_rate : nativeData.rate () = 1 := by norm_num [nativeData, mind,
  A595Carried.Source.withGain, withDrive, withResidue, EquationInstance.drift,
  RationalMind.toInstance, data, A630GameLearning.Source.data]

theorem native_horizon : nativeData.τ () = 1 := by norm_num [nativeData, mind,
  A595Carried.Source.withGain, withDrive, withResidue, EquationInstance.drift,
  RationalMind.toInstance, data, A630GameLearning.Source.data]

theorem native_beta : nativeData.β = 1 / 2 := by norm_num [nativeData, mind,
  A595Carried.Source.withGain, withDrive, withResidue, EquationInstance.drift,
  RationalMind.toInstance, data, A630GameLearning.Source.data]

def start (side : Fin 2) : State
  | .inr (.inl i) => if i = 0 then 1 else 0
  | .inr (.inr (.inr (i, _))) => if i = 0 then 1 else 0
  | .inr (.inr (.inl (i, b, _))) => if i = 0 then (if b = 0 then (if side = 0 then 1 else 0) else 1) else 0
  | _ => 0

theorem start_physical (side : Fin 2) : PhysicalMindState (start side) := by
  constructor <;> intros <;> simp only [mindActivity, mindTrace, start] <;> split_ifs <;> norm_num

def initialInput (side : Fin 2) : Fin 4 → ℝ :=
  ![if side = 0 then 9899 / 10100 else 19933 / 6700, 0, 1, 1]

def initialMode : Fin 4 → ℝ := fun i ↦ if i = 0 then 1 else 0

theorem initial_drive (side : Fin 2) :
    nativeData.drive (initialInput side 0) (initialMode 0) (mindValue (start side) 0) =
      if side = 0 then 1 else 3 := by
  fin_cases side <;> norm_num [native_drive, drive, valueMass, Saturation.magnitude,
    Saturation.ratio, initialInput, initialMode, mindValue, start]

theorem initial_presence_rate (side : Fin 2) (i : Fin 4) :
    assembledPresenceRate nativeData (start side) i = 0 := by
  simp only [assembledPresenceRate, Fintype.sum_unique]
  have h := native_presence_derivative (mindTrace (start side) i) ((start_physical side).2 i)
  rw [h]
  simp only [mindActivity, mindTrace, start, sub_self, mul_zero]

theorem initial_residual (side : Fin 2) (b : Fin 2) :
    assembledResidual nativeData (initialInput side) (start side) () b =
      if b = 0 then (if side = 0 then 0 else 1) else 0 := by
  simp only [assembledResidual, native_reward, initial_presence_rate, native_presence]
  fin_cases side <;> fin_cases b <;>
    norm_num [nativeData, mind, A595Carried.Source.withGain, withResidue, withDrive,
      EquationInstance.drift, RationalMind.toInstance, data, A630GameLearning.Source.data,
      initialInput, mindTrace, mindValue, start, Fin.sum_univ_four]

theorem initial_gain (side : Fin 2) :
    rowGain nativeData (initialInput side) (start side) = if side = 0 then 1 else 2 := by
  fin_cases side <;> norm_num [rowGain, native_gain, initial_residual, Fin.sum_univ_two]

end
end MindFormal.A695LearningValue.Concept
