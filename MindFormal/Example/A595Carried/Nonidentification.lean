import MindFormal.Example.A595Carried.SourceDrive
import MindFormal.Example.A595Carried.SourceGain
import MindFormal.Run.A595Carried.FirstReturn
import MindFormal.Run.RetellingSeparation.NativeRelease
import MindFormal.Tools.A595Carried.ShortHit

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.Nonidentification
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators Topology
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev Coord := CoordinateIndex (Fin 3) 2 Unit Unit

/-- RC10 paragraph 2's rational skeleton, before replacing D and M by
their printed bounded-magnitude and rational surprise formulas. -/
def data : RationalMind 3 2 Unit Unit Coord where
  horizons := [()]
  rates := [()]
  ν := 1
  σ := 1
  g := 1/20
  β := 1/2
  η := ![1/10,1/5]
  τ := fun _ ↦ 1
  rate := fun _ ↦ 1
  driveInput := 1
  driveFocus := 1/8
  residue := fun _ ↦ 1/100
  presence := fun _ ↦ 1
  delivery := fun b i ↦ if (b=0 ∧ i=1) ∨ (b=1 ∧ i=2) then 1 else 0
  response := fun b c ↦ if b=c then 1 else 0
  gainFloor := 1/5
  gainWeight := fun _ _ ↦ 0
  gainCap := 1
  sensed := Finset.univ
  primary := {1,2}
  attentionActivity := 1
  attentionValue := fun _ _ ↦ 1/1000
  outputActivity := 1
  outputValue := fun b _ ↦ if b=0 then 2 else -1
  outputs := fun i ↦ decide (i=0)
  awarenessBar := 1/10
  attentionBar := 1/10
  actionBar := 1/2
  pause := fun _ ↦ 1/5
  loading := fun c j ↦ match c with
    | .inr (.inr (.inr _)) => 0
    | _ => if j=c then 1 else 0
  start := fun _ ↦ 0
  schedule := []

theorem data_admissible : data.Admissible := by decide +kernel

def mind (ε : ℝ) : EquationInstance 3 2 Unit Unit Coord :=
  Source.withGain (Source.withDrive (data.toInstance data_admissible ε) (1/8) (1/10) 1 0)
    (1/10) (1/10)

theorem admitted {ε : ℝ} (hε : 0<ε) : InstanceAdmission (mind ε) :=
  Source.withGain_admitted _
    (Source.withDrive_admitted _ (data.admission data_admissible hε)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num)

theorem amplitude_eq (ε : ℝ) (z : InstanceArguments 3 2 Unit Unit) :
    (mind ε).amplitude z=PageFamily.matrix ε := by
  funext c j
  rcases c with c | (c | (c | c)) <;>
    simp only [mind,Source.withDrive,Source.withGain,data,RationalMind.toInstance,
      PageFamily.matrix]
  all_goals first | (split_ifs <;> norm_num) | norm_num

def initial (high : Bool) : PhysicalState 3 2 Unit Unit :=
  ⟨fun c ↦ match c with
    | .inl _ => 1/100
    | .inr (.inl _) => 1/5
    | .inr (.inr (.inl (i,b,_))) => if i=0 then (if b=0 then (if high then 1 else 0) else 1) else 0
    | .inr (.inr (.inr _)) => 1/5,
    by constructor <;> intros <;> norm_num [mindActivity,mindTrace]⟩

def returned (h : FiniteActionHistory (Fin 3)) : Fin 3 → ℝ :=
  if (h.val 0).2=Sum.inl 0 then ![1/5,1/5,1/10] else ![1/5,2/5,3/10]

def program : InputProgram 3 where
  read := fun p ↦ returned p.2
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
    fin_cases i <;> dsimp [returned] <;> split_ifs <;> norm_num
  nonnegative := by
    intro p i
    fin_cases i <;> dsimp [returned] <;> split_ifs <;> norm_num

def calendar : EpisodeCalendar := ⟨0,0,0,1⟩

def experiment {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω Coord)
    (hB : CompletedEquationGround B) (ε : ℝ) (hε : 0<ε) (high : Bool) :
    StateExperiment Ω 3 2 Unit Unit Coord :=
  episodeExperiment (mind ε) (admitted hε) B hB program
    (fun _ i hi ↦ False.elim (hi (Finset.mem_univ i))) (initial high) calendar
    (fun _ ↦ ε) (fun _ ↦ hε) (by
      intro z hz c
      rw [amplitude_eq]
      rcases c with c | (c | (c | c)) <;> simp [PageFamily.matrix,sq_nonneg])

variable {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω Coord)
  (hB : CompletedEquationGround B) {ε : ℝ} (hε : 0<ε) (high : Bool)

theorem initial_state (ω : Ω) :
    ((experiment B hB ε hε high).supportHistory ω).state 0=(initial high).val :=
  physicalGlobal_state_zero _

theorem initial_scores : (∀ i,mindActivity (initial high).val i=1/5) ∧
    ((mind ε).reads.output (physicalReadState 0 (initial true))=6/5) ∧
    ((mind ε).reads.output (physicalReadState 0 (initial false))= -4/5) := by
  constructor
  · intro i; rfl
  · norm_num [mind,Source.withDrive,Source.withGain,data,RationalMind.toInstance,
      RationalMind.readMap,linearRead_apply,physicalReadState,initial,mindActivity,mindValue,
      Fin.sum_univ_succ]

theorem initial_focus (ω : Ω) (H : ℝ) (hH : 0≤H) :
    ((((experiment B hB ε hε high).supportHistory ω).native H true).search 0).event=some (0,0) := by
  let D := (experiment B hB ε hε high).supportHistory ω
  have hz : D.realPath 0=initial high := Subtype.ext (initial_state B hB hε high ω)
  apply RetellingSeparation.event_at_release _ (D.native H true).initial_release hH 0
  · change 0≤(mind ε).reads.guards true (D.realPath 0) 0
    rw [hz]
    cases high <;> norm_num [PhysicalNativeReads.guards,mind,Source.withDrive,Source.withGain,data,
      RationalMind.toInstance,RationalMind.readMap,linearRead_apply,physicalReadState,
      initial,mindActivity,mindValue,Fin.sum_univ_succ]
  · intro j hj _
    change (mind ε).reads.scores true (D.realPath 0) j<
      (mind ε).reads.scores true (D.realPath 0) 0
    rw [hz]
    fin_cases high <;> fin_cases j <;>
      norm_num [PhysicalNativeReads.scores,mind,Source.withDrive,Source.withGain,data,
        RationalMind.toInstance,RationalMind.readMap,linearRead_apply,physicalReadState,
        initial,mindActivity,mindValue,Fin.sum_univ_succ] at *

theorem strong_initial_act (ω : Ω) (H : ℝ) (hH : 0≤H) :
    ((((experiment B hB ε hε true).supportHistory ω).native H false).search 0).event=some (0,0) := by
  let D := (experiment B hB ε hε true).supportHistory ω
  have hz : D.realPath 0=initial true := Subtype.ext (initial_state B hB hε true ω)
  apply RetellingSeparation.event_at_release _ (D.native H false).initial_release hH 0
  · change 0≤(mind ε).reads.guards false (D.realPath 0) 0
    rw [hz]
    norm_num [PhysicalNativeReads.guards,mind,Source.withDrive,Source.withGain,data,
      RationalMind.toInstance,RationalMind.readMap,linearRead_apply,physicalReadState,
      initial,mindActivity,mindValue,Fin.sum_univ_succ]
  · intro j hj hq
    change 0≤(mind ε).reads.guards false (D.realPath 0) j at hq
    rw [hz] at hq
    fin_cases j <;>
      norm_num [PhysicalNativeReads.guards,mind,Source.withDrive,Source.withGain,data,
        RationalMind.toInstance] at *

end
end MindFormal.A595Carried.Nonidentification
