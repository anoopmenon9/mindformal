import MindFormal.Example.A695LearningValue.ConceptFunctions
import MindFormal.Run.A695LearningValue.ControlledEnergy
import MindFormal.Run.A695LearningValue.ControlledGlobal
import MindFormal.Tools.A695LearningValue.SmoothControls

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Formation
noncomputable section
open Set MeasureTheory AccessibleOutcome
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev Sources := Noisy 4 2 Unit
abbrev State := MindState (Fin 4) 2 Unit Unit
abbrev Coord := CoordinateIndex (Fin 4) 2 Unit Unit

def epsilon : ℝ := 1 / 1000000

/-- Features 0 and 1 are sensed primary ports, 2 is the nonsensed blank,
and 3 supplies a strict common native focus and action record. -/
def data : RationalMind 4 2 Unit Unit Sources where
  horizons := [()]
  rates := [()]
  ν := 1
  σ := 1
  g := 1 / 100
  β := 1 / 2
  η := fun b ↦ if b=0 then 1 else 2
  τ := fun _ ↦ 1
  rate := fun _ ↦ 1
  driveInput := 1
  driveFocus := 1
  residue := fun _ ↦ 0
  presence := fun _ ↦ 1
  delivery := fun b i ↦ if b=0 then (if i=0 then 1 else 0) else (if i=1 then 1 else 0)
  response := fun b c ↦ if b=c then 1 else 0
  gainFloor := 1
  gainWeight := fun _ _ ↦ 0
  gainCap := 0
  sensed := {0,1,3}
  primary := {0,1}
  attentionActivity := 1
  attentionValue := fun b _ ↦ if b=0 then 1 / 1000000 else -(1 / 1000000)
  outputActivity := 1
  outputValue := fun b _ ↦ if b=0 then 1 / 1000000 else -(1 / 500000)
  outputs := fun i ↦ decide (i=3)
  awarenessBar := 9 / 100
  attentionBar := 1
  actionBar := 1
  pause := fun c ↦ if c then 1 else 2
  loading := fun c j ↦ if noisyIndex j = c then 1 else 0
  start := fun _ ↦ 0
  schedule := []

theorem data_admitted : data.Admissible := by decide +kernel

/-- One fixed instance: every noisy coordinate has its own positive
unit loading. No equation or writer is disabled. -/
def mind : EquationInstance 4 2 Unit Unit Sources :=
  A595Carried.Source.withGain
    (Concept.withResidue (Concept.withDrive (data.toInstance data_admitted 1) epsilon)
      epsilon) (-1) 2

theorem admitted : InstanceAdmission mind :=
  Concept.withGain_admitted _
    (Concept.withResidue_admitted _
      (Concept.withDrive_admitted _ (data.admission data_admitted (by norm_num))
        (by norm_num [epsilon])) (by norm_num [epsilon]))
    (by norm_num) (by norm_num)

def constant : ConstantInstanceNoise mind :=
  ⟨fun c j ↦ data.loading c j,fun _ ↦ by
    funext c j
    change (1 : ℝ) * (data.loading c j : ℝ) = _
    rw [one_mul]⟩

def drift := canonicalPresenceData mind.drift

theorem regular : PhysicalCoefficientRegularity drift :=
  canonicalPresence_regular_of_primitives _ admitted.regular admitted.presence_derivative_lipschitz

def startState : State
  | .inr (.inl i) => if i=3 then 2 else 0
  | .inr (.inr (.inr (i,_))) => if i=3 then 2 else 0
  | _ => 0

theorem start_physical : PhysicalMindState startState := by
  constructor <;> intros <;> simp only [mindActivity,mindTrace,startState] <;>
    split_ifs <;> norm_num

def start : PhysicalState 4 2 Unit Unit := ⟨startState,start_physical⟩

theorem candidate_blank :
    (∀ i, mindRelation startState 2 i = 0 ∧ mindRelation startState i 2 = 0) ∧
      mindActivity startState 2 = 0 ∧ mindTrace startState 2 () = 0 ∧
        2 ∉ mind.sensed := by
  simp [mindRelation,mindActivity,mindTrace,startState,mind,
    A595Carried.Source.withGain,Concept.withResidue,Concept.withDrive,
    RationalMind.toInstance,data]

theorem loading_identity (v : Sources → ℝ) :
    (fun c ↦ ∑ j, constant.matrix c j * v j) =
      fullLoading (Λ := Unit) (ContinuousLinearEquiv.refl ℝ (Sources → ℝ)) v := by
  have hm (c : Coord) (j : Sources) :
      constant.matrix c j = if noisyIndex j=c then (1 : ℝ) else 0 := by
    change (↑(if noisyIndex j=c then (1 : ℚ) else 0) : ℝ) = _
    split_ifs <;> norm_num
  simp only [hm]
  funext c
  rcases c with ij | (i | (iba | il))
  all_goals
    simp [noisyIndex,fullLoading,noisyInclusion,ContinuousLinearMap.pi_apply,ite_mul]

theorem original_rows (v : Sources → ℝ) :
    (∀ i j, (∑ k, constant.matrix (.inl (i,j)) k * v k) = v (.inl (i,j))) ∧
    (∀ i, (∑ k, constant.matrix (.inr (.inl i)) k * v k) = v (.inr (.inl i))) ∧
    (∀ i b, (∑ k, constant.matrix (.inr (.inr (.inl (i,b,())))) k * v k) =
      v (.inr (.inr (i,b,())))) ∧
    (∀ i, (∑ k, constant.matrix (.inr (.inr (.inr (i,())))) k * v k) = 0) := by
  have he := loading_identity v
  exact ⟨fun i j ↦ congrFun he (.inl (i,j)),fun i ↦ congrFun he (.inr (.inl i)),
    fun i b ↦ congrFun he (.inr (.inr (.inl (i,b,())))),
    fun i ↦ congrFun he (.inr (.inr (.inr (i,()))))⟩

end
end MindFormal.A695LearningValue.Formation
