import MindFormal.Example.A595Carried.Nonidentification
import MindFormal.Example.A595Carried.SourceReads

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.Active
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev Coord := Nonidentification.Coord

/-- The source RC10.7 primitive data. Only the outcome is primary and
the cue/outcome channels are sensed; the target input is identically zero. -/
def data : RationalMind 3 2 Unit Unit Coord :=
  {Nonidentification.data with
    g := 1/10
    η := ![1,2]
    residue := fun _ ↦ 0
    delivery := fun b i ↦ if i=2 then (if b=0 then 1 else 1/2) else 0
    gainFloor := 1
    sensed := {0,2}
    primary := {2}
    awarenessBar := 1/20
    attentionBar := 2/5
    actionBar := 0
    outputs := fun i ↦ decide (i=1)
    pause := fun _ ↦ 1}

theorem data_admissible : data.Admissible := by decide +kernel

def mind (ε ω : ℝ) : EquationInstance 3 2 Unit Unit Coord :=
  let I := Source.withAttention
    (Source.withGain (Source.withDrive (data.toInstance data_admissible ε)
      1 (1/10) 1 1) 0 1) (1/1000)
  {I with reads := {I.reads with actionBar := ω}}

theorem admitted {ε : ℝ} (hε : 0<ε) (ω : ℝ) : InstanceAdmission (mind ε ω) := by
  have A := Source.withAttention_admitted _
    (Source.withGain_admitted _
      (Source.withDrive_admitted _ (data.admission data_admissible hε)
        (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)≤1/10)
        (by norm_num : (0:ℝ)≤1) (by norm_num : (0:ℝ)≤1))
      (by norm_num : (0:ℝ)≤0) (by norm_num : (0:ℝ)<1)) (by norm_num : (0:ℝ)<1/1000)
  exact {A with}

def initial : PhysicalState 3 2 Unit Unit :=
  ⟨fun c ↦ match c with
    | .inl (i,j) => if i=1 ∧ j=0 then 4 else 0
    | .inr (.inl i) => ![1/4,1/10,1/2] i
    | .inr (.inr (.inl (_,b,_))) => if b=0 then 1/10 else 1/20
    | .inr (.inr (.inr (i,_))) => ![1/4,1/10,1/2] i,
    by constructor <;> intro i <;> (try intro _) <;> fin_cases i <;>
      norm_num [mindActivity,mindTrace]⟩

def before : Fin 3 → ℝ := ![2,0,2]
def after : Fin 3 → ℝ := ![3,0,1]
def focus : Fin 3 → ℝ := ![0,0,1]
def horizon : ℝ≥0 := 1/1000000
def gamma : ℝ := 3433/81170+183/2000

theorem delivery_eq (ε ω : ℝ) (u : Fin 3 → ℝ) (b : Fin 2) :
    (mind ε ω).delivery (fun i ↦ u i.val) b=if b=0 then u 2 else u 2/2 := by
  change (∑ i : {i : Fin 3 // i∈data.primary},(data.delivery b i.val:ℝ)*u i.val)=_
  rw [← Finset.sum_subtype data.primary (fun _ ↦ Iff.rfl)
    (fun i ↦ (data.delivery b i:ℝ)*u i)]
  fin_cases b <;> norm_num [data]
  ring

/-- Exact initial full field evaluation, retaining D4, both structural
writers and every vector value element. This is not an assigned score jet. -/
theorem initial_drift (ε ω : ℝ) :
    (assembledDrift (mind ε ω).drift before focus initial.val (.inr (.inl 1))=
      3433/81170-1/10) ∧
    (assembledDrift (mind ε ω).drift before focus initial.val (.inr (.inr (.inl (1,0,()))))=
      383/2000) ∧
    (assembledDrift (mind ε ω).drift before focus initial.val (.inr (.inr (.inl (1,1,()))))=
      383/2000) := by
  norm_num [assembledDrift,mind,Source.withDrive,Source.withGain,Source.withAttention,
    data,Nonidentification.data,RationalMind.toInstance,EquationInstance.drift,
    Source.drive,PageFamily.gain,before,focus,initial,mindActivity,mindValue,mindTrace,
    mindRelation,Saturation.magnitude,Saturation.ratio,Fin.sum_univ_succ,
    linearForm_apply,assembledInputs,normalizedTarget,pool,rawInput,positivePartTransform,
    oneContentDriftData,assembledResidual,assembledPresenceRate]
  rw [delivery_eq,delivery_eq]
  norm_num

theorem initial_score_slope (ε ω : ℝ) :
    assembledDrift (mind ε ω).drift before focus initial.val (.inr (.inl 1))+
      2*assembledDrift (mind ε ω).drift before focus initial.val (.inr (.inr (.inl (1,0,()))))-
      assembledDrift (mind ε ω).drift before focus initial.val (.inr (.inr (.inl (1,1,()))))=gamma := by
  obtain ⟨hx,hv,hw⟩ := initial_drift ε ω
  rw [hx,hv,hw]
  norm_num [gamma]

end
end MindFormal.A595Carried.Active
