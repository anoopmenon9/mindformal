import MindFormal.Example.InspectionTiming.Records

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

/-! SF1 Boundary's retained-output cases, on its expressly permitted
initially-qualified branch. Presentation and attention use separate pairs.
The live action gate still reads every output's current score. -/
namespace MindFormal.InspectionTiming.Outside
noncomputable section
open Set MeasureTheory
open scoped NNReal

def initialActivity (attention outside : Bool) (i : Fin 4) : ℝ :=
  if attention then (if i=0 then 19/100 else if i=2 then 18/100 else 0)
  else if i=3 then 4/5 else if outside then (if i=1 then 1/5 else 0)
  else if i=0 then 1/2 else 0

def initialValue (attention outside : Bool) (i : Fin 4) : ℝ :=
  if attention && !outside && decide (i=0) then 3/10 else (utility i:ℝ)

def start (attention outside : Bool) : PhysicalState 4 2 Unit Unit :=
  ⟨fun c ↦ match c with
    | .inr (.inl i) => initialActivity attention outside i
    | .inr (.inr (.inl (i,b,_))) => if b=0 then initialValue attention outside i else 0
    | _ => 0, by
      constructor
      · intro i
        dsimp [mindActivity,initialActivity]
        split_ifs <;> norm_num
      · intro i l
        norm_num [mindTrace]⟩

@[simp] theorem start_x (attention outside : Bool) (i : Fin 4) :
    mindActivity (start attention outside).val i=initialActivity attention outside i := rfl
@[simp] theorem start_v (attention outside : Bool) (i : Fin 4) (b : Fin 2) (τ : Unit) :
    mindValue (start attention outside).val i b τ=if b=0 then initialValue attention outside i
      else 0 := rfl

def focusLabel (attention : Bool) : Fin 4 := if attention then 0 else 3
def actLabel (attention outside : Bool) : Fin 4 := if outside then (if attention then 2 else 1)
  else 0

variable {Ω : Type*} [MeasurableSpace Ω]

def experiment (B : EquationGround Ω Coord) (hB : CompletedEquationGround B)
    (attention outside : Bool) : StateExperiment Ω 4 2 Unit Unit Coord :=
  { InspectionTiming.experiment B hB true with
    start := ⟨fun _ ↦ start attention outside,measurable_const⟩
    start_sq := by
      change MemLp (fun _ : Ω ↦ (start attention outside).val) 2 B.μ
      let := B.probability
      exact memLp_const _
    horizon := 1/5 }

end
end MindFormal.InspectionTiming.Outside
