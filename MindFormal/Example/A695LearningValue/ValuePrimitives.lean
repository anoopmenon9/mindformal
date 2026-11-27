import MindFormal.Example.A695LearningValue.SquareDrive
import MindFormal.Example.A630GameLearning.Primitives
import MindFormal.Run.GroupsWorld.FiniteAdmission

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695LearningValue.ValueDelay
noncomputable section
open Set
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev Coord := CoordinateIndex (Fin 4) 2 Unit Unit
abbrev State := MindState (Fin 4) 2 Unit Unit
abbrev Sources := A630GameLearning.Source.Sources
abbrev GroupSources := Fin 2 × Sources
abbrev originalSource := A630GameLearning.Source.originalSource

/-- Finite positive parameters in the printed four-content corner. All
nontrace original loading rows are independent and nonzero. -/
def data : RationalMind 4 2 Unit Unit Sources :=
  {A630GameLearning.Source.data with
    ν := 1 / 10000000000
    σ := 1
    g := 1 / 10
    η := fun b ↦ if b = 0 then 1 / 32 else 1 / 2
    residue := fun _ ↦ 1 / 100
    presence := fun _ ↦ 1
    delivery := fun b i ↦ if b = 0 then (if i = 2 then 1 else 0) else (if i = 3 then 1 else 0)
    attentionActivity := 1
    attentionValue := fun _ _ ↦ 1 / 100
    outputActivity := 1
    outputValue := fun b _ ↦ if b = 0 then 1 / 100 else -(1 / 100)
    awarenessBar := 0
    attentionBar := -1
    actionBar := -1
    pause := fun c ↦ if c then 1 / 10 else 1 / 5}

theorem data_admitted : data.Admissible := by decide +kernel

def groupData (a : Fin 2) : RationalMind 4 2 Unit Unit GroupSources :=
  {data with loading := fun c j ↦ if j.1 = a then data.loading c j.2 else 0}

theorem groupData_admitted (a : Fin 2) : (groupData a).Admissible := by
  refine {data_admitted with
    activity_noise := ?_, relation_noise := ?_, value_noise := ?_, trace_noise := ?_}
  · intro i
    exact ⟨(a, .inr (.inl i)), by simp [groupData, data, A630GameLearning.Source.data,
      A630GameLearning.Source.originalSource]⟩
  · intro i j
    exact ⟨(a, .inl (i, j)), by simp [groupData, data, A630GameLearning.Source.data,
      A630GameLearning.Source.originalSource]⟩
  · intro i t
    exact ⟨0, (a, .inr (.inr (i, 0))), by
      simp [groupData, data, A630GameLearning.Source.data,
        A630GameLearning.Source.originalSource]⟩
  · intro i l j
    simp [groupData, data, A630GameLearning.Source.data]

def mind (a : Fin 2) (epsilon : ℝ) : EquationInstance 4 2 Unit Unit GroupSources :=
  A595Carried.Source.withGain
    (ValueFamily.withDrive ((groupData a).toInstance (groupData_admitted a) epsilon) 1 (1 / 100)) 0 1

theorem admitted (a : Fin 2) {epsilon : ℝ} (he : 0 < epsilon) :
    InstanceAdmission (mind a epsilon) :=
  A595Carried.Source.withGain_admitted _
    (ValueFamily.withDrive_admitted _ ((groupData a).admission (groupData_admitted a) he)
      (by norm_num) (by norm_num)) (by norm_num) (by norm_num)

def constantNoise (a : Fin 2) (epsilon : ℝ) : ConstantInstanceNoise (mind a epsilon) :=
  ⟨fun c j ↦ epsilon * (groupData a).loading c j, fun _ ↦ rfl⟩

def start : State
  | .inr (.inr (.inr _)) => 1
  | _ => 0

theorem start_physical : PhysicalMindState start := by
  constructor <;> intros <;> norm_num [mindActivity, mindTrace, start]

def nativeData : MindDriftData (Fin 4) 2 Unit Unit := (mind 0 1).drift

theorem mind_drift (a : Fin 2) (epsilon : ℝ) : (mind a epsilon).drift = nativeData := rfl

theorem native_presence (r : Unit → ℝ) : nativeData.presence r = r () := by
  simp [nativeData, mind, A595Carried.Source.withGain, ValueFamily.withDrive,
    groupData, data, RationalMind.toInstance, EquationInstance.drift]

theorem native_presence_derivative (r : Unit → ℝ) (hr : 0 ≤ r) :
    nativeData.presenceDerivative r () = 1 := by
  have hh := data.presenceDerivative_eq data_admitted r hr ()
  change (data.drift data_admitted).presenceDerivative r () = 1
  simpa only [data, Rat.cast_one] using hh

theorem native_response (z : Fin 2 → ℝ) : nativeData.response z = z := by
  ext b
  fin_cases b <;> simp [nativeData, mind, A595Carried.Source.withGain, ValueFamily.withDrive,
    groupData, data, A630GameLearning.Source.data, RationalMind.toInstance, EquationInstance.drift,
    Fin.sum_univ_two]

theorem native_reward (u : Fin 4 → ℝ) (b : Fin 2) :
    nativeData.reward u b = if b = 0 then u 2 else u 3 := by
  change (∑ i : {i // i ∈ data.primary}, (data.delivery b i : ℝ) * u i) = _
  rw [← Finset.sum_subtype data.primary (fun _ ↦ Iff.rfl)
    (fun j : Fin 4 ↦ (data.delivery b j : ℝ) * u j)]
  fin_cases b <;> norm_num [data, A630GameLearning.Source.data]

theorem native_parameters :
    nativeData.activity.ν = 1 / 10000000000 ∧ nativeData.activity.g = 1 / 10 ∧
    nativeData.rate () = 1 ∧ nativeData.τ () = 1 ∧
    (∀ b, nativeData.η b = if b = 0 then 1 / 32 else 1 / 2) := by
  norm_num [nativeData, mind, A595Carried.Source.withGain, ValueFamily.withDrive,
    groupData, data, A630GameLearning.Source.data, RationalMind.toInstance, EquationInstance.drift]

theorem native_gain (z : Unit → Fin 2 → ℝ) :
    nativeData.gain z = 1 + (∑ t, ∑ b, z t b) / (1 + ∑ t, ∑ b, z t b) := by
  simp [nativeData, mind, A595Carried.Source.withGain, ValueFamily.withDrive,
    EquationInstance.drift, PageFamily.gain, Saturation.ratio]

end
end MindFormal.A695LearningValue.ValueDelay
