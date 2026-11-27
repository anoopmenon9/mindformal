import MindFormal.Example.A630GameLearning.Admission

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695GamesRoles.Learner
noncomputable section
open Set
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev Coord := CoordinateIndex (Fin 7) 2 Unit Unit
abbrev State := MindState (Fin 7) 2 Unit Unit
abbrev MemberSources := (Fin 7×Fin 7) ⊕ (Fin 7 ⊕ (Fin 7×Fin 2))
abbrev Sources := Fin 2×MemberSources

def originalSource : Coord → MemberSources
  | .inl ij => .inl ij
  | .inr (.inl i) => .inr (.inl i)
  | .inr (.inr (.inl (i,b,_))) => .inr (.inr (i,b))
  | .inr (.inr (.inr _)) => .inl (0,0)

/-- Two prediction ports, a cue, two outputs and two primary carriers.
The rational skeleton is independent of the preparation arm. -/
def data : RationalMind 7 2 Unit Unit MemberSources where
  horizons := [()]
  rates := [()]
  ν := 1
  σ := 3/10
  g := 1/10000000000
  β := 1/2
  η := fun b ↦ if b=0 then 36 else 72
  τ := fun _ ↦ 1
  rate := fun _ ↦ 1
  driveInput := 1
  driveFocus := 1
  residue := fun _ ↦ -1
  presence := fun _ ↦ 1
  delivery := fun b i ↦ if b=0 then (if i=5 then 1 else 0) else (if i=6 then 1 else 0)
  response := fun b c ↦ if b=c then 1 else 0
  gainFloor := 1
  gainWeight := fun _ _ ↦ 0
  gainCap := 0
  sensed := Finset.univ
  primary := {5,6}
  attentionActivity := 1
  attentionValue := fun _ _ ↦ 0
  outputActivity := 100
  outputValue := fun b _ ↦ if b=0 then 1 else -1
  outputs := fun i ↦ decide (i=0 ∨ i=1)
  awarenessBar := 1/20
  attentionBar := 1/20
  actionBar := 7
  pause := fun c ↦ if c then 1/5 else 1
  loading := fun c j ↦ match c with
    | .inr (.inr (.inr _)) => 0
    | _ => if j=originalSource c then 1 else 0
  start := fun _ ↦ 0
  schedule := []

theorem data_admitted : data.Admissible := by decide +kernel

def groupData (a : Fin 2) (multiplier : ℕ) : RationalMind 7 2 Unit Unit Sources :=
  {data with
    actionBar := if a=0 then 1/10 else 7
    delivery := fun b i ↦ (multiplier:ℚ)*data.delivery b i
    loading := fun c j ↦ if j.1=a then data.loading c j.2 else 0}

theorem groupData_admitted (a : Fin 2) (multiplier : ℕ) :
    (groupData a multiplier).Admissible := by
  refine {data_admitted with
    delivery_nonneg := ?_
    activity_noise := ?_,relation_noise := ?_,value_noise := ?_,trace_noise := ?_}
  · intro b i
    exact mul_nonneg (Nat.cast_nonneg _) (data_admitted.delivery_nonneg b i)
  · intro i
    exact ⟨(a,.inr (.inl i)),by simp [groupData,data,originalSource]⟩
  · intro i j
    exact ⟨(a,.inl (i,j)),by simp [groupData,data,originalSource]⟩
  · intro i t
    exact ⟨0,(a,.inr (.inr (i,0))),by simp [groupData,data,originalSource]⟩
  · intro i l j
    simp [groupData,data]

theorem original_source_count : Fintype.card Sources = 140 := by
  simp [Sources,MemberSources,Fintype.card_prod,Fintype.card_sum]

end
end MindFormal.A695GamesRoles.Learner
