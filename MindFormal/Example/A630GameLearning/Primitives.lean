import MindFormal.Example.A630GameLearning.Functions
import MindFormal.Run.ConstantAdapter
import MindFormal.Tools.A630GameLearning.Comparison

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630GameLearning.Source
noncomputable section
open Set
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev Coord := CoordinateIndex (Fin 4) 2 Unit Unit
abbrev State := MindState (Fin 4) 2 Unit Unit
abbrev Sources := (Fin 4×Fin 4) ⊕ (Fin 4 ⊕ (Fin 4×Fin 2))
abbrev GroupSources := Fin 2×Sources

def originalSource : Coord → Sources
  | .inl ij => .inl ij
  | .inr (.inl i) => .inr (.inl i)
  | .inr (.inr (.inl (i,b,_))) => .inr (.inr (i,b))
  | .inr (.inr (.inr _)) => .inl (0,0)

def data : RationalMind 4 2 Unit Unit Sources where
  horizons := [()]
  rates := [()]
  ν := 1
  σ := 3/10
  g := 1/40
  β := 1/2
  η := fun b ↦ if b=0 then 1 else 2
  τ := fun _ ↦ 1
  rate := fun _ ↦ 1
  driveInput := 1
  driveFocus := 1
  residue := fun _ ↦ -1
  presence := fun _ ↦ 1
  delivery := fun b i ↦ if b=0 then (if i=2 then 8 else 0) else (if i=3 then 1 else 0)
  response := fun b c ↦ if b=c then 1 else 0
  gainFloor := 1
  gainWeight := fun _ _ ↦ 0
  gainCap := 0
  sensed := Finset.univ
  primary := {2,3}
  attentionActivity := 1
  attentionValue := fun _ _ ↦ 0
  outputActivity := 1
  outputValue := fun _ _ ↦ 0
  outputs := fun i ↦ decide (i=0 ∨ i=1)
  awarenessBar := 1/20
  attentionBar := 1/20
  actionBar := 1/25
  pause := fun c ↦ if c then 1/5 else 1
  loading := fun c j ↦ match c with
    | .inr (.inr (.inr _)) => 0
    | _ => if j=originalSource c then 1 else 0
  start := fun _ ↦ 0
  schedule := []

theorem data_admitted : data.Admissible := by decide +kernel

def groupData (a : Fin 2) : RationalMind 4 2 Unit Unit GroupSources :=
  {data with loading := fun c j ↦ if j.1=a then data.loading c j.2 else 0}

theorem groupData_admitted (a : Fin 2) : (groupData a).Admissible := by
  refine {data_admitted with
    activity_noise := ?_,relation_noise := ?_,value_noise := ?_,trace_noise := ?_}
  · intro i
    exact ⟨(a,.inr (.inl i)),by simp [groupData,data,originalSource]⟩
  · intro i j
    exact ⟨(a,.inl (i,j)),by simp [groupData,data,originalSource]⟩
  · intro i t
    exact ⟨0,(a,.inr (.inr (i,0))),by simp [groupData,data,originalSource]⟩
  · intro i l j
    simp [groupData,data]

def withFunctions {J : Type*} (I : EquationInstance 4 2 Unit Unit J)
    (epsilon : ℝ) : EquationInstance 4 2 Unit Unit J :=
  {I with
    drive := drive epsilon
    residue := fun r ↦ -epsilon*r ()
    gain := gain epsilon
    reads := {I.reads with
      attention := ⟨fun z ↦ attention epsilon z.val,
        (A640SharedReports.Source.output_lipschitz epsilon).continuous.comp continuous_subtype_val⟩
      output := ⟨fun z ↦ output epsilon z.val,
        (output_lipschitz epsilon).continuous.comp continuous_subtype_val⟩}}

def mind (a : Fin 2) (epsilon : ℝ) : EquationInstance 4 2 Unit Unit GroupSources :=
  withFunctions ((groupData a).toInstance (groupData_admitted a) (epsilon^2)) epsilon

def constantNoise (a : Fin 2) (epsilon : ℝ) : ConstantInstanceNoise (mind a epsilon) :=
  ⟨fun c j ↦ epsilon^2*(groupData a).loading c j,fun _ ↦ rfl⟩

def start (z : ℝ) : State
  | .inl _ => 0
  | .inr (.inl i) => Comparison.presence z i
  | .inr (.inr (.inl (i,b,_))) => Comparison.entering i b
  | .inr (.inr (.inr (i,_))) => Comparison.presence z i

theorem start_physical {z : ℝ} (hz : z ∈ Icc (-(1/10):ℝ) (1/10)) : PhysicalMindState (start z) := by
  constructor
  · intro i
    fin_cases i <;> norm_num [mindActivity,start,Comparison.presence] <;> linarith [hz.1,hz.2]
  · intro i l
    fin_cases i <;> norm_num [mindTrace,start,Comparison.presence] <;> linarith [hz.1,hz.2]

theorem original_source_count : Fintype.card GroupSources = 56 := by
  simp [GroupSources,Sources,Fintype.card_prod,Fintype.card_sum]

theorem scalar_noise (a : Fin 2) (epsilon : ℝ) (z : InstanceArguments 4 2 Unit Unit) :
    (∀ i j, (mind a epsilon).amplitude z (.inl (i,j)) (a,.inl (i,j)) = epsilon^2) ∧
    (∀ i, (mind a epsilon).amplitude z (.inr (.inl i)) (a,.inr (.inl i)) = epsilon^2) ∧
    (∀ i b, (mind a epsilon).amplitude z (.inr (.inr (.inl (i,b,()))))
      (a,.inr (.inr (i,b))) = epsilon^2) ∧
    (∀ i l j, (mind a epsilon).amplitude z (.inr (.inr (.inr (i,l)))) j = 0) := by
  simp [mind,withFunctions,RationalMind.toInstance,groupData,data,originalSource]

end
end MindFormal.A630GameLearning.Source
