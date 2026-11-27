import MindFormal.Example.A595Carried.Nonidentification
import MindFormal.Example.A595Carried.SourceReads
import MindFormal.Run.A595Carried.NativeReference
import MindFormal.Run.A640Settings.ReferenceCalculus
import MindFormal.Run.A640Settings.ModeReference

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630EncounterLaws.Opposite
noncomputable section
open Set MeasureTheory A595Carried A640Settings
open scoped BigOperators NNReal Topology
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev Coord := CoordinateIndex (Fin 3) 2 Unit Unit
abbrev State := MindState (Fin 3) 2 Unit Unit

/-- Knobs are gain shape, one value-kind learning rate, and the attended
drive coefficient. In each low/high pair every other primitive is fixed.
The two sides choose opposite cases, retaining the full normalization
pool, both II writers, both value kinds and the original row sources. -/
def data (knob : Fin 3) (up high : Bool) : RationalMind 3 2 Unit Unit Coord :=
  {Nonidentification.data with
    σ := 1/100
    g := 1/20
    η := fun b ↦ if knob=1 ∧ high ∧ b=(if up then 0 else 1) then 2 else 1
    driveFocus := if knob=2 ∧ high then 2 else 1
    residue := fun _ ↦ 1
    delivery := fun b i ↦ if i=2 then (if b=0 then 1 else 1/2) else 0
    primary := {2}
    attentionValue := fun _ _ ↦ 0
    outputValue := fun b _ ↦ if knob=1 then (if b=0 then 1/100 else -1/100) else 0
    awarenessBar := 1/10
    attentionBar := 1/4
    outputs := fun i ↦ decide (i=if up then 2 else 0)
    pause := fun _ ↦ 1}

theorem data_admissible (knob : Fin 3) (up high : Bool) : (data knob up high).Admissible := by
  fin_cases knob <;> cases up <;> cases high <;> decide +kernel

def mind (knob : Fin 3) (up high : Bool) (ε bar : ℝ) :
    EquationInstance 3 2 Unit Unit Coord :=
  let I := Source.withGain ((data knob up high).toInstance (data_admissible knob up high) ε)
      0 (if knob=0 ∧ high then 2 else 1)
  {I with reads := {I.reads with actionBar := bar}}

theorem admitted (knob : Fin 3) (up high : Bool) {ε : ℝ} (hε : 0<ε) (bar : ℝ) :
    InstanceAdmission (mind knob up high ε bar) := by
  have hm : 0<(if knob=0 ∧ high then 2 else 1 : ℝ) := by split_ifs <;> norm_num
  have A := Source.withGain_admitted _
    ((data knob up high).admission (data_admissible knob up high) hε)
      (offset:=0) (by norm_num) hm
  exact {A with}

def initial : PhysicalState 3 2 Unit Unit :=
  ⟨fun c ↦ match c with
    | .inl _ => 0
    | .inr (.inl i) => ![1/5,1/5,3/10] i
    | .inr (.inr (.inl _)) => 0
    | .inr (.inr (.inr _)) => 1/4,
    by constructor
       · intro i; fin_cases i <;> norm_num [mindActivity]
       · intro i l; norm_num [mindTrace]⟩

def input : Fin 3 → ℝ := fun _ ↦ 1
def focus : Fin 3 → ℝ := heldMode (some 2)
def program : InputProgram 3 where
  read := fun _ ↦ input
  measurable := measurable_const
  bound := 1
  bound_nonneg := by norm_num
  bounded := fun _ ↦ by
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤1)).mpr
    intro i
    norm_num [input]
  nonnegative := fun _ _ ↦ by norm_num [input]

theorem initial_focus (G : PhysicalGlobalData 3 2 Unit Unit)
    (knob : Fin 3) (up high : Bool) (ε bar : ℝ)
    (hi : G.state 0=initial.val) (hr : G.reads=(mind knob up high ε bar).reads) (H : ℝ≥0) :
    ((G.native H true).search 0).event=some (0,2) := by
  have hz : G.realPath 0=initial := Subtype.ext hi
  apply RetellingSeparation.event_at_release _ (G.native H true).initial_release H.coe_nonneg 2
  · rw [hr,hz]
    norm_num [mind,Source.withOutput,Source.withGain,RationalMind.toInstance,data,
      Nonidentification.data,PhysicalNativeReads.guards,physicalReadState,
      RationalMind.readMap,linearRead_apply,initial,mindActivity,mindValue,min_def]
  · intro j hj hq
    rw [hr,hz]
    fin_cases j <;>
      norm_num [mind,Source.withOutput,Source.withGain,RationalMind.toInstance,data,
        Nonidentification.data,PhysicalNativeReads.scores,physicalReadState,
        RationalMind.readMap,linearRead_apply,initial,mindActivity,mindValue] at *

theorem pulse_eq (G : PhysicalGlobalData 3 2 Unit Unit)
    (knob : Fin 3) (up high : Bool) (ε bar : ℝ)
    (hi : G.state 0=initial.val) (hr : G.reads=(mind knob up high ε bar).reads)
    (hp : G.pause true=1) (H : ℝ≥0) {t : ℝ} (ht : t∈Icc (0:ℝ) H) (ht1 : t<1) :
    G.pulse t=focus := by
  exact first_focus G H 2 (initial_focus G knob up high ε bar hi hr H) ht (by rw [hp];exact ht1)

def reference (knob : Fin 3) (up high : Bool) : PhysicalGlobalData 3 2 Unit Unit :=
  program.nativeReference (mind knob up high 1 1) (admitted knob up high (by norm_num) 1) initial

def horizon : ℝ≥0 := ⟨1/2,by norm_num⟩

def comparison (knob : Fin 3) (up high : Bool) :
    LearningReference (reference knob up high).data horizon := by
  let G := reference knob up high
  let R := ResponsivePerturbation.reference G rfl horizon
  apply constantModeReference R input focus
  · intro i; norm_num [input]
  · intro i; simp only [focus,heldMode]; split_ifs <;> simp
  · intro t ht
    rw [(ResponsivePerturbation.reference_input_mode G rfl horizon t ⟨ht.1.le,ht.2⟩).1]
    exact program.reference_input _ _ initial ⟨ht.1.le,ht.2⟩
  · intro t ht
    rw [(ResponsivePerturbation.reference_input_mode G rfl horizon t ⟨ht.1.le,ht.2⟩).2]
    exact pulse_eq G knob up high 1 1 (physicalGlobal_state_zero _) rfl (by
      change (mind knob up high 1 1).pause true=1
      norm_num [mind,Source.withOutput,Source.withGain,RationalMind.toInstance,data,
        Nonidentification.data]) horizon
      ⟨ht.1.le,ht.2⟩ (ht.2.trans_lt (by change (1/2:ℝ)<1; norm_num))

end
end MindFormal.A630EncounterLaws.Opposite
