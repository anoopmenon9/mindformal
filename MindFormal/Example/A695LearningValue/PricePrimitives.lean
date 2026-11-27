import MindFormal.Example.A695LearningValue.PriceFunctions
import MindFormal.Run.AccessibleOutcome.Coordinates
import MindFormal.Run.GroupsWorld.FiniteAdmission

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Price
noncomputable section
open Set MeasureTheory AccessibleOutcome
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev Coord := CoordinateIndex (Fin 7) 2 Unit Unit
abbrev Sources := Noisy 7 2 Unit
abbrev State := MindState (Fin 7) 2 Unit Unit

def f (i : Fin 2) : Fin 7 := i.castLE (by norm_num)
def fine (i : Fin 2) : Fin 7 := ⟨i.val+2,by omega⟩
def hub : Fin 7 := 4

/-- Seven fixed contents: two features, two fine concepts, the hub and
two separate primary ports. Y=O=0 keeps both native clocks quiet; the
concept read below is an explicitly declared activity passage read. -/
def data : RationalMind 7 2 Unit Unit Sources where
  horizons := [()]
  rates := [()]
  ν := 1
  σ := 1/100
  g := 37/400
  β := 9/10
  η := fun b ↦ if b=0 then 1 else 2
  τ := fun _ ↦ 1
  rate := fun _ ↦ 1
  driveInput := 1
  driveFocus := 1
  residue := fun _ ↦ 0
  presence := fun _ ↦ 1
  delivery := fun b i ↦ if (b=0 ∧ i=5) ∨ (b=1 ∧ i=6) then 10000 else 0
  response := fun b c ↦ if b=c then 1 else 0
  gainFloor := 1
  gainWeight := fun _ _ ↦ 0
  gainCap := 0
  sensed := Finset.univ
  primary := {5,6}
  attentionActivity := 0
  attentionValue := fun _ _ ↦ 0
  outputActivity := 0
  outputValue := fun _ _ ↦ 0
  outputs := fun _ ↦ true
  awarenessBar := 1
  attentionBar := 1
  actionBar := 1
  pause := fun c ↦ if c then 1 else 2
  loading := fun c j ↦ if noisyIndex j=c then 1 else 0
  start := fun _ ↦ 0
  schedule := []

theorem data_admitted : data.Admissible := by decide +kernel

def informationData : RationalMind 7 2 Unit Unit Sources :=
  {data with σ:=1,g:=1/10}

theorem informationData_admitted : informationData.Admissible := by decide +kernel

def epsilon : ℝ := 1/1000000000000

def mind (information : Bool) (noise : ℝ) : EquationInstance 7 2 Unit Unit Sources :=
  withDrive
    (if information then informationData.toInstance informationData_admitted noise
      else data.toInstance data_admitted noise) epsilon

theorem admitted (information : Bool) {noise : ℝ} (hn : 0 < noise) :
    InstanceAdmission (mind information noise) := by
  apply withDrive_admitted _ _ (by norm_num [epsilon])
  cases information
  · exact data.admission data_admitted hn
  · exact informationData.admission informationData_admitted hn

def constant (information : Bool) (noise : ℝ) : ConstantInstanceNoise (mind information noise) :=
  ⟨fun c j ↦ noise*data.loading c j,fun _ ↦ by cases information <;> rfl⟩

def drift (information : Bool) : MindDriftData (Fin 7) 2 Unit Unit :=
  canonicalPresenceData (mind information 1).drift

theorem drift_presence (information : Bool) (r : Unit → ℝ) :
    (drift information).presence r=r () := by
  cases information <;> simp [drift,canonicalPresenceData,mind,withDrive,
    RationalMind.toInstance,EquationInstance.drift,data,informationData]

theorem quiet (information : Bool) (noise : ℝ) (X : PhysicalState 7 2 Unit Unit)
    (c : Bool) (i : Fin 7) : (mind information noise).reads.guards c X i < 0 := by
  cases information <;> cases c
  all_goals
    simp [mind,withDrive,RationalMind.toInstance,data,informationData,
      PhysicalNativeReads.guards,RationalMind.readMap,linearRead_apply,
      physicalReadState]

theorem mind_drift (information : Bool) (noise : ℝ) :
    canonicalPresenceData (mind information noise).drift = drift information := by
  cases information <;> rfl

theorem regular (information : Bool) : PhysicalCoefficientRegularity (drift information) :=
  canonicalPresence_regular_of_primitives _
    (admitted information (by norm_num : (0 : ℝ) < 1)).regular
    (admitted information (by norm_num : (0 : ℝ) < 1)).presence_derivative_lipschitz

theorem native_rate (information : Bool) (l : Unit) : (drift information).rate l = 1 := by
  cases information <;> norm_num [drift,canonicalPresenceData,mind,withDrive,
    RationalMind.toInstance,EquationInstance.drift,data,informationData]

theorem native_nu (information : Bool) : (drift information).activity.ν = 1 := by
  cases information <;> norm_num [drift,canonicalPresenceData,mind,withDrive,
    RationalMind.toInstance,EquationInstance.drift,data,informationData]

theorem loading_identity (information : Bool) (noise : ℝ) (z : Sources → ℝ) (c : Coord) :
    (∑ j, (constant information noise).matrix c j * z j) =
      noise * fullLoading (Λ := Unit) (ContinuousLinearEquiv.refl ℝ (Sources → ℝ)) z c := by
  have hm (c : Coord) (j : Sources) : (constant information noise).matrix c j =
      noise * (if noisyIndex j=c then (1 : ℝ) else 0) := by
    change noise * (↑(if noisyIndex j=c then (1 : ℚ) else 0) : ℝ) = _
    split_ifs <;> norm_num
  simp only [hm, mul_assoc, ← Finset.mul_sum]
  congr 1
  rcases c with ij | (i | (iba | il))
  all_goals simp [noisyIndex,fullLoading,noisyInclusion,ContinuousLinearMap.pi_apply,ite_mul]

end
end MindFormal.A695LearningValue.Price
