import MindFormal.Run.A640Settings.SmoothDrive
import MindFormal.Example.A595Carried.Nonidentification
import MindFormal.Example.A595Carried.SourceReads

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640Settings.Native
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev Coord := CoordinateIndex (Fin 3) 2 Unit Unit
abbrev State := MindState (Fin 3) 2 Unit Unit

/-- Mode 0 is MS1.4; modes 1 and 2 are MS6.2a and MS6.2b. High changes
only eta+ in the first mode and only the trace rate in the other two. -/
def data (mode : Fin 3) (high : Bool) : RationalMind 3 2 Unit Unit Coord :=
  {A595Carried.Nonidentification.data with
    g := 1/10
    η := ![if mode=0 ∧ high then 2 else 1,3]
    rate := fun _ ↦ if mode=0 then 1 else if high then 1/2 else 2
    residue := fun _ ↦ if mode=0 then 0 else 1
    delivery := fun b i ↦ if i=2 then (if b=0 then 1 else 1/2) else 0
    sensed := if mode=1 then {1,2} else Finset.univ
    primary := {2}
    awarenessBar := 1/10
    attentionBar := 2/5
    actionBar := if mode=2 then 1/5 else 2/5
    outputs := fun i ↦ if mode=2 then decide (i=2) else true
    pause := fun _ ↦ 1}

theorem data_admissible (mode : Fin 3) (high : Bool) : (data mode high).Admissible := by
  fin_cases mode <;> cases high <;> decide +kernel

def mind (mode : Fin 3) (high : Bool) (ε a : ℝ) : EquationInstance 3 2 Unit Unit Coord :=
  let I := A595Carried.Source.withOutput
    (A595Carried.Source.withAttention
      (A595Carried.Source.withGain
        (smoothDriveInstance ((data mode high).toInstance (data_admissible mode high) ε)) 0 1) (1/10)) (1/10)
  {I with reads := {I.reads with awarenessBar := a}}

theorem admitted (mode : Fin 3) (high : Bool) {ε a : ℝ} (hε : 0<ε) (ha : 0≤a) :
    InstanceAdmission (mind mode high ε a) := by
  have A := A595Carried.Source.withOutput_admitted _
    (A595Carried.Source.withAttention_admitted _
      (A595Carried.Source.withGain_admitted _
        (smooth_drive_admission _ ((data mode high).admission (data_admissible mode high) hε))
        (by norm_num : (0:ℝ)≤0) (by norm_num : (0:ℝ)<1))
      (by norm_num : (0:ℝ)<1/10)) (by norm_num : (0:ℝ)<1/10)
  exact {A with awareness_nonnegative := ha}

def initial (mode : Fin 3) : PhysicalState 3 2 Unit Unit :=
  ⟨fun c ↦ match c with
    | .inl _ => 0
    | .inr (.inl i) => if mode=2 then ![1/2,1/4,1/4] i else ![1/4,1/4,1/2] i
    | .inr (.inr (.inl _)) => 0
    | .inr (.inr (.inr (i,_))) =>
      if mode=1 then ![3/4,1/4,1/2] i else if mode=2 then 1/4 else ![1/4,1/4,1/2] i,
    by constructor <;> intro i <;> (try intro l) <;> fin_cases mode <;> fin_cases i <;>
      norm_num [mindActivity,mindTrace]⟩

def before (mode : Fin 3) : Fin 3 → ℝ := if mode=0 then ![1,1,1/2] else ![0,1,1/2]
def after (mode : Fin 3) : Fin 3 → ℝ := if mode=0 then ![1,1,1] else ![0,1,1]
def focusIndex (mode : Fin 3) : Fin 3 := if mode=2 then 0 else 2
def focus (mode : Fin 3) : Fin 3 → ℝ := heldMode (some (focusIndex mode))

def returned (mode : Fin 3) (h : FiniteActionHistory (Fin 3)) : Fin 3 → ℝ :=
  if (h.val 0).2=Sum.inl 2 then after mode else before mode

def program (mode : Fin 3) : A595Carried.InputProgram 3 where
  read := fun p ↦ returned mode p.2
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
    fin_cases mode <;> fin_cases i <;> dsimp [returned] <;> split_ifs <;> norm_num [before,after]
  nonnegative := by
    intro p i
    fin_cases mode <;> fin_cases i <;> dsimp [returned] <;> split_ifs <;> norm_num [before,after]

theorem amplitude_eq (mode : Fin 3) (high : Bool) (ε a : ℝ) (z : InstanceArguments 3 2 Unit Unit) :
    (mind mode high ε a).amplitude z=PageFamily.matrix ε := by
  funext c j
  rcases c with c | (c | (c | c)) <;>
    simp only [mind,A595Carried.Source.withOutput,A595Carried.Source.withAttention,
      A595Carried.Source.withGain,smoothDriveInstance,data,A595Carried.Nonidentification.data,
      RationalMind.toInstance,PageFamily.matrix]
  all_goals first | (split_ifs <;> norm_num) | norm_num

def constantNoise (mode : Fin 3) (high : Bool) (ε a : ℝ) : ConstantInstanceNoise (mind mode high ε a) :=
  ⟨_,amplitude_eq mode high ε a⟩

theorem delivery_eq (mode : Fin 3) (high : Bool) (ε a : ℝ) (u : Fin 3 → ℝ) (b : Fin 2) :
    (mind mode high ε a).delivery (fun i ↦ u i.val) b=if b=0 then u 2 else u 2/2 := by
  change (∑ i : {i : Fin 3 // i∈(data mode high).primary},
    ((data mode high).delivery b i.val:ℝ)*u i.val)=_
  rw [← Finset.sum_subtype (data mode high).primary (fun _ ↦ Iff.rfl)
    (fun i ↦ ((data mode high).delivery b i:ℝ)*u i)]
  fin_cases b <;> norm_num [data]
  ring

end
end MindFormal.A640Settings.Native
