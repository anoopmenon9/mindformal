import MindFormal.Example.A640SharedReports.Admission
import MindFormal.Run.ConstantAdapter

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640SharedReports.Source
noncomputable section
open Set
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev Coord:=CoordinateIndex (Fin 3) 2 Unit Unit
abbrev State:=MindState (Fin 3) 2 Unit Unit
abbrev Sources:=(Fin 3×Fin 3)⊕(Fin 3⊕(Fin 3×Fin 2))

def originalSource:Coord→Sources
  | .inl ij => .inl ij
  | .inr (.inl i) => .inr (.inl i)
  | .inr (.inr (.inl (i,b,_))) => .inr (.inr (i,b))
  | .inr (.inr (.inr _)) => .inl (0,0)

def data (floor flip fanout:Bool):RationalMind 3 2 Unit Unit Sources where
  horizons:=[()]
  rates:=[()]
  ν:=1000000
  σ:=if floor then 12 else 1
  g:=1/10000000
  β:=1/2
  η:=fun b ↦ if flip then (if b=0 then 2 else 1) else (if b=0 then 1 else 2)
  τ:=fun _ ↦ 1
  rate:=fun _ ↦ 1000000
  driveInput:=1
  driveFocus:=1
  residue:=fun _ ↦ 0
  presence:=fun _ ↦ 1
  delivery:=fun _ _ ↦ 0
  response:=fun b c ↦ if b=c then 1 else 0
  gainFloor:=1
  gainWeight:=fun _ _ ↦ 0
  gainCap:=0
  sensed:=Finset.univ
  primary:={0,1}
  attentionActivity:=1
  attentionValue:=fun _ _ ↦ 0
  outputActivity:=1
  outputValue:=fun _ _ ↦ 0
  outputs:=fun i ↦ decide (i≠2)
  awarenessBar:=1/1000000
  attentionBar:=1/25
  actionBar:=if fanout then 1/20 else 9/50
  pause:=fun c ↦ if c then (if flip then 1/5 else 1/10)
    else (if fanout then 1/10000 else 1/100000)
  loading:=fun c j ↦ match c with
    | .inr (.inr (.inr _)) => 0
    | _ => if j=originalSource c then 1 else 0
  start:=fun _ ↦ 0
  schedule:=[]

theorem data_admitted (floor flip fanout:Bool):(data floor flip fanout).Admissible:=by
  cases floor <;> cases flip <;> cases fanout <;> decide +kernel

def groupData {A:Type} [Fintype A] (a:A) (floor flip fanout:Bool):
    RationalMind 3 2 Unit Unit (A×Sources):=
  {data floor flip fanout with
    loading:=fun c j ↦ if j.1=a then (data floor flip fanout).loading c j.2 else 0}

theorem groupData_admitted {A:Type} [Fintype A] (a:A) (floor flip fanout:Bool):
    (groupData a floor flip fanout).Admissible:=by
  refine {data_admitted floor flip fanout with
    activity_noise:=?_,relation_noise:=?_,value_noise:=?_,trace_noise:=?_}
  · intro i
    exact ⟨(a,.inr (.inl i)),by simp [groupData,data,originalSource]⟩
  · intro i j
    exact ⟨(a,.inl (i,j)),by simp [groupData,data,originalSource]⟩
  · intro i t
    exact ⟨0,(a,.inr (.inr (i,0))),by simp [groupData,data,originalSource]⟩
  · intro i l j
    simp [groupData,data]

def mind {A:Type} [Fintype A] (a:A) (floor flip fanout:Bool) (epsilon noise:ℝ):
    EquationInstance 3 2 Unit Unit (A×Sources):=
  withFunctions ((groupData a floor flip fanout).toInstance
    (groupData_admitted a floor flip fanout) noise)
    ⟨0,by simp [groupData,data,RationalMind.toInstance]⟩
    ⟨1,by simp [groupData,data,RationalMind.toInstance]⟩ epsilon

theorem admitted {A:Type} [Fintype A] (a:A) (floor flip fanout:Bool)
    {epsilon noise:ℝ} (he:0 < epsilon) (hn:0 < noise):
    InstanceAdmission (mind a floor flip fanout epsilon noise):=
  withFunctions_admitted _ ((groupData a floor flip fanout).admission
    (groupData_admitted a floor flip fanout) hn) _ _ he

def constantNoise {A:Type} [Fintype A] (a:A) (floor flip fanout:Bool) (epsilon noise:ℝ):
    ConstantInstanceNoise (mind a floor flip fanout epsilon noise):=
  ⟨fun c j ↦ noise*(groupData a floor flip fanout).loading c j,fun _ ↦ rfl⟩

def zeroStart:PhysicalState 3 2 Unit Unit:=⟨0,by constructor <;> intros <;> rfl⟩

theorem original_source_count (N:ℕ):Fintype.card (Fin N×Sources)=18*N:=by
  simp [Sources,Fintype.card_prod,Fintype.card_sum]
  omega

/-- The floor parameter changes only the normalization floor. All native
functions, original source rows, zero preparation, bars and clocks agree. -/
theorem floor_only {A:Type} [Fintype A] (a:A) (flip fanout:Bool) (epsilon noise:ℝ):
    {mind a true flip fanout epsilon noise with
      activity:=(mind a false flip fanout epsilon noise).activity}=
        mind a false flip fanout epsilon noise:=rfl

theorem scalar_noise {A:Type} [Fintype A] (a:A) (floor flip fanout:Bool)
    (epsilon noise:ℝ) (z:InstanceArguments 3 2 Unit Unit):
    (∀ i j,(mind a floor flip fanout epsilon noise).amplitude z (.inl (i,j)) (a,.inl (i,j))=noise) ∧
    (∀ i,(mind a floor flip fanout epsilon noise).amplitude z (.inr (.inl i)) (a,.inr (.inl i))=noise) ∧
    (∀ i b,(mind a floor flip fanout epsilon noise).amplitude z (.inr (.inr (.inl (i,b,()))))
      (a,.inr (.inr (i,b)))=noise) ∧
    (∀ i l j,(mind a floor flip fanout epsilon noise).amplitude z (.inr (.inr (.inr (i,l)))) j=0):=by
  simp [mind,withFunctions,RationalMind.toInstance,groupData,data,originalSource]

end
end MindFormal.A640SharedReports.Source
