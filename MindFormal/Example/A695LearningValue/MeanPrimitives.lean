import MindFormal.Example.A695LearningValue.ConceptPrimitives
import MindFormal.Example.A695LearningValue.SquareDrive
import MindFormal.Run.A595Carried.Episodes
import MindFormal.Run.RetellingSeparation.CoupledPermutation
import MindFormal.Run.RetellingSeparation.GroundPermutation

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.NativeMean
noncomputable section
open Set MeasureTheory A595Carried
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev Coord := Concept.Coord
abbrev State := Concept.State
abbrev Sources := Concept.Sources

/-- Every parameter is fixed across the two entering-activity histories.
Residue is linear and positive; the two element rates are unequal. -/
def data : RationalMind 4 2 Unit Unit Sources :=
  {Concept.data with
    residue := fun _ ↦ 1/100
    attentionValue := fun _ _ ↦ 1/100
    outputValue := fun b _ ↦ if b=0 then 1/100 else -(1/100)
    awarenessBar := 1/5
    attentionBar := 1/5
    actionBar := 1/5}

theorem data_admitted : data.Admissible := by decide +kernel

def mind (noise : ℝ) : EquationInstance 4 2 Unit Unit Sources :=
  A595Carried.Source.withGain
    (ValueFamily.withDrive (data.toInstance data_admitted noise) (1/100) (1/100)) (-1) 2

theorem admitted {noise : ℝ} (hn : 0 < noise) : InstanceAdmission (mind noise) :=
  Concept.withGain_admitted _
    (ValueFamily.withDrive_admitted _ (data.admission data_admitted hn)
      (by norm_num) (by norm_num)) (by norm_num) (by norm_num)

def constantNoise (noise : ℝ) : ConstantInstanceNoise (mind noise) :=
  ⟨fun c j ↦ noise*data.loading c j,fun _ ↦ rfl⟩

def start (side : Bool) : PhysicalState 4 2 Unit Unit :=
  ⟨fun c ↦ match c with
    | .inr (.inl i) => if i=0 then (if side then 1/8 else 1/4)
        else if i=1 then (if side then 1/4 else 1/8) else 1/16
    | .inr (.inr (.inr (i,_))) => if i=0 ∨ i=1 then 1/4 else 0
    | _ => 0,
   by constructor
      · intro i; simp only [mindActivity]; split_ifs <;> norm_num
      · intro i l; simp only [mindTrace]; split_ifs <;> norm_num⟩

def swap : Fin 4 ≃ Fin 4 := Equiv.swap 0 1

def swapSources : Sources ≃ Sources :=
  Equiv.sumCongr (Equiv.prodCongr swap swap)
    (Equiv.sumCongr swap (Equiv.prodCongr swap (Equiv.refl _)))

theorem start_swapped : (start true).val=ContentPermutation.state swap (start false).val := by
  funext c
  rcases c with ij | (i | (ib | il))
  · rfl
  · fin_cases i <;>
      norm_num [start,ContentPermutation.state,ContentPermutation.coord,swap,Equiv.swap_apply_def]
  · rfl
  · rcases il with ⟨i,l⟩
    fin_cases i <;>
      norm_num [start,ContentPermutation.state,ContentPermutation.coord,swap,Equiv.swap_apply_def]

theorem native_presence (noise : ℝ) (r : Unit → ℝ) :
    (mind noise).drift.presence r=r () := by
  simp [mind,A595Carried.Source.withGain,ValueFamily.withDrive,
    RationalMind.toInstance,EquationInstance.drift,data,Concept.data]

theorem native_residue (noise : ℝ) (r : Unit → ℝ) :
    (mind noise).drift.residue r=(1/100)*r () := by
  simp [mind,A595Carried.Source.withGain,ValueFamily.withDrive,
    RationalMind.toInstance,EquationInstance.drift,data,Concept.data]

theorem native_reward (noise : ℝ) (u : Fin 4 → ℝ) (b : Fin 2) :
    (mind noise).drift.reward u b=if b=0 then u 2 else u 3 := by
  change (∑ i : {i // i ∈ data.primary},(data.delivery b i : ℝ)*u i)=_
  rw [← Finset.sum_subtype data.primary (fun _ ↦ Iff.rfl)
    (fun i : Fin 4 ↦ (data.delivery b i : ℝ)*u i)]
  fin_cases b <;> norm_num [data,Concept.data,A630GameLearning.Source.data]

def traceRow : Coord → Bool
  | .inr (.inr (.inr _)) => true
  | _ => false

theorem loading_row (noise : ℝ) (c : Coord) (j : Sources) :
    (constantNoise noise).matrix c j =
      if traceRow c then 0 else
        if j=A630GameLearning.Source.originalSource c then noise else 0 := by
  rcases c with ij | (i | (ib | il)) <;>
    dsimp [constantNoise,data,Concept.data,A630GameLearning.Source.data,traceRow] <;>
    (first | split_ifs | skip) <;> norm_num

theorem original_loading (noise : ℝ) (c : Coord) :
    ∀ z : Sources → ℝ, (∑ j, (constantNoise noise).matrix c j*z j)=
      if traceRow c then 0 else noise*z (A630GameLearning.Source.originalSource c) := by
  intro z
  simp_rw [loading_row]
  by_cases h : traceRow c <;> simp [h,ite_mul]

end
end MindFormal.A695LearningValue.NativeMean
