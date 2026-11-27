import MindFormal.Example.A640Settings.Primitives
import MindFormal.Example.A595Carried.ActiveNoise
import MindFormal.Run.A595Carried.FullReference
import MindFormal.Run.A641Practice.ShortNative
import MindFormal.Run.A641Practice.Contrast

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice.Maintenance
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
abbrev Coord := CoordinateIndex (Fin 3) 2 Unit Unit
abbrev State := MindState (Fin 3) 2 Unit Unit

def data : RationalMind 3 2 Unit Unit Coord :=
  {A595Carried.Nonidentification.data with
    g := 1/10
    η := ![1,2]
    driveFocus := 1/1000
    residue := fun _ ↦ 0
    delivery := fun b i ↦ if i=2 then (if b=0 then 1 else 1/2) else 0
    sensed := Finset.univ
    primary := {2}
    awarenessBar := 1/10
    attentionBar := 1/10
    actionBar := 1/10
    outputs := fun _ ↦ true
    pause := fun _ ↦ 1}

theorem data_admissible : data.Admissible := by decide +kernel

def mind (ε : ℝ) : EquationInstance 3 2 Unit Unit Coord :=
  A595Carried.Source.withOutput
    (A595Carried.Source.withAttention
      (A595Carried.Source.withGain
        (A595Carried.Source.withDrive (data.toInstance data_admissible ε)
          (1/1000) (1/1000) 1 0) 0 1) (1/100)) (1/100)

theorem admitted {ε : ℝ} (hε : 0<ε) : InstanceAdmission (mind ε) := by
  exact A595Carried.Source.withOutput_admitted _
    (A595Carried.Source.withAttention_admitted _
      (A595Carried.Source.withGain_admitted _
        (A595Carried.Source.withDrive_admitted _ (data.admission data_admissible hε)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (by norm_num) (by norm_num)) (by norm_num)) (by norm_num)

def initial (positive : Bool) : PhysicalState 3 2 Unit Unit :=
  ⟨fun c ↦ match c with
    | .inl (i,j) => if i=0 ∧ j=1 then 1/20 else 0
    | .inr (.inl i) => if i=0 then 1/4 else
      if positive then (if i=1 then 1/5 else 0) else (if i=2 then 1/5 else 0)
    | .inr (.inr (.inl _)) => 0
    | .inr (.inr (.inr (i,_))) => if i=0 then 1/4 else
      if positive then (if i=1 then 1/5 else 0) else (if i=2 then 1/5 else 0),
    by constructor <;> intro i <;> (try intro l) <;> cases positive <;> fin_cases i <;>
      norm_num [mindActivity,mindTrace]⟩

def after (positive : Bool) : Fin 3 → ℝ :=
  ![if positive then 99/1000 else 0,51/1000,1/10]
def before (paid positive : Bool) : Fin 3 → ℝ :=
  ![if positive then 99/1000 else 0,1/20,if paid then 0 else 1/10]
def focus : Fin 3 → ℝ := heldMode (some 0)
def returned (paid positive : Bool) (h : FiniteActionHistory (Fin 3)) : Fin 3 → ℝ :=
  if (h.val 0).2=Sum.inl 0 then after positive else before paid positive

def program (paid positive : Bool) : A595Carried.InputProgram 3 where
  read := fun p ↦ returned paid positive p.2
  measurable := by
    unfold returned
    apply Measurable.ite (measurableSet_eq_fun
      (((measurable_pi_apply 0).comp (measurable_subtype_coe.comp measurable_snd)).snd)
      measurable_const) <;> exact measurable_const
  bound := 1
  bound_nonneg := by norm_num
  bounded := by
    intro p
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤1)).mpr
    intro i
    cases paid <;> cases positive <;> fin_cases i <;> dsimp [returned] <;>
      split_ifs <;> norm_num [before,after]
  nonnegative := by
    intro p i
    cases paid <;> cases positive <;> fin_cases i <;> dsimp [returned] <;>
      split_ifs <;> norm_num [before,after]

theorem amplitude_eq (ε : ℝ) (z : InstanceArguments 3 2 Unit Unit) :
    (mind ε).amplitude z=PageFamily.matrix ε := by
  funext c j
  rcases c with c | (c | (c | c)) <;>
    simp only [mind,A595Carried.Source.withOutput,A595Carried.Source.withAttention,
      A595Carried.Source.withGain,A595Carried.Source.withDrive,data,
      A595Carried.Nonidentification.data,RationalMind.toInstance,PageFamily.matrix]
  all_goals first | (split_ifs <;> norm_num) | norm_num

def constantNoise (ε : ℝ) : ConstantInstanceNoise (mind ε) := ⟨_,amplitude_eq ε⟩
def horizon : ℝ≥0 := 1/2

def experiment {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω Coord)
    (hB : CompletedEquationGround B) (ε : ℝ) (hε : 0<ε) (paid positive : Bool) :
    StateExperiment Ω 3 2 Unit Unit Coord :=
  A595Carried.episodeExperiment (mind ε) (admitted hε) B hB (program paid positive)
    (fun _ i hi ↦ by change i∉data.sensed at hi;simp [data] at hi)
    (initial positive) ⟨0,0,0,horizon⟩ (fun _ ↦ ε) (fun _ ↦ hε) (by
      intro z hz c
      rw [amplitude_eq]
      rcases c with c | (c | (c | c)) <;> simp [PageFamily.matrix,sq_nonneg])

theorem initial_events (G : PhysicalGlobalData 3 2 Unit Unit) (positive : Bool)
    (hi : G.state 0=(initial positive).val) (hr : G.reads=(mind 1).reads)
    (H : ℝ≥0) (c : Bool) : ((G.native H c).search 0).event=some (0,0) := by
  have hz : G.realPath 0=initial positive := Subtype.ext hi
  apply RetellingSeparation.event_at_release _ (G.native H c).initial_release H.coe_nonneg 0
  · rw [hr,hz]
    cases c <;> cases positive <;>
      norm_num [mind,A595Carried.Source.withOutput,A595Carried.Source.withAttention,
        PhysicalNativeReads.guards,physicalReadState,PageFamily.score,initial,
        mindActivity,mindValue,A595Carried.Source.withGain,A595Carried.Source.withDrive,
        data,A595Carried.Nonidentification.data,RationalMind.toInstance,min_def]
  · intro j hj hq
    change 0≤G.reads.guards c (G.realPath 0) j at hq
    rw [hr,hz] at hq ⊢
    cases c <;> cases positive <;> fin_cases j <;>
      norm_num [mind,A595Carried.Source.withOutput,A595Carried.Source.withAttention,
        PhysicalNativeReads.guards,PhysicalNativeReads.scores,physicalReadState,PageFamily.score,
        initial,mindActivity,mindValue,A595Carried.Source.withGain,A595Carried.Source.withDrive,
        data,A595Carried.Nonidentification.data,RationalMind.toInstance,min_def] at *

theorem after_nonneg (positive : Bool) (i : Fin 3) : 0≤after positive i := by
  cases positive <;> fin_cases i <;> norm_num [after]
theorem after_bound (positive : Bool) : ‖after positive‖≤1 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤1)).mpr
  intro i
  cases positive <;> fin_cases i <;> norm_num [after]
theorem focus_binary (i : Fin 3) : focus i=0 ∨ focus i=1 := by
  fin_cases i <;> simp [focus,heldMode]

end
end MindFormal.A641Practice.Maintenance
