import MindFormal.Example.A641Practice.RecruitmentFinite
import MindFormal.Run.TraceWindowBounds

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Practice.Joint
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
open Preparation (Coord State mind relationBank)

def scale : ℝ := 1/1000000
def duration : ℝ := 1/100000
def allowance : ℝ := 1/1000000000000000

/-- The two factors have equal nonzero entering traces but no acquired
consequence links. Both arms have this same complete entering state. -/
def initial : PhysicalState 6 2 Unit Unit :=
  ⟨fun c ↦ match c with
    | .inl _ => 0
    | .inr (.inl i) => if i=1 then 1/2 else if i=2 then 2/5 else 0
    | .inr (.inr (.inl _)) => 0
    | .inr (.inr (.inr (i,_))) => if i=1 ∨ i=2 then 1/2 else 0,
    by constructor <;> intro i <;> (try intro l) <;> fin_cases i <;>
      norm_num [mindActivity,mindTrace]⟩

def teaching (joint : Bool) (t : ℝ) : Fin 6 → ℝ :=
  if 0 ≤ t ∧ t ≤ duration then
    if joint then ![1,1,1,0,0,0] else
      if t < duration/2 then ![0,1,0,0,0,0] else ![0,0,1,0,0,0]
  else 0

theorem teaching_measurable (joint : Bool) : Measurable (teaching joint) := by
  unfold teaching
  have hs : MeasurableSet {t : ℝ | 0 ≤ t ∧ t ≤ duration} := measurableSet_Icc
  apply Measurable.ite hs
  · cases joint
    · simp only [Bool.false_eq_true,ite_false]
      exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
        measurable_const measurable_const
    · simp only [ite_true]
      exact measurable_const
  · exact measurable_const

theorem teaching_bounds (joint : Bool) (t : ℝ) (i : Fin 6) :
    teaching joint t i∈Icc (0:ℝ) 1 := by
  unfold teaching
  split_ifs <;> fin_cases i <;> norm_num

theorem teaching_primary (joint : Bool) (t : ℝ) (i : Fin 6) (hi : 4 ≤ i.val) :
    teaching joint t i=0 := by
  have h : i=4 ∨ i=5 := by omega
  rcases h with rfl | rfl <;> unfold teaching <;> split_ifs <;> norm_num

def returned (joint : Bool) (p : ℝ × FiniteActionHistory (Fin 6)) : Fin 6 → ℝ :=
  teaching joint p.1+Preparation.returned 0 false false p

theorem supplement_bound (p : ℝ × FiniteActionHistory (Fin 6)) (i : Fin 6) :
    Preparation.returned 0 false false p i ≤ 1 := by
  by_cases hi : i.val < 4
  · rw [Preparation.returned_core 0 false false p i hi]
    norm_num [Preparation.diagnostic]
  · have h : i=4 ∨ i=5 := by omega
    rcases h with rfl | rfl
    · have hb := Preparation.returned_primary (by norm_num : (0:ℝ)∈Icc 0 1) false false p 0
      exact (le_abs_self _).trans (hb.trans (by norm_num))
    · have hb := Preparation.returned_primary (by norm_num : (0:ℝ)∈Icc 0 1) false false p 1
      exact (le_abs_self _).trans (hb.trans (by norm_num))

def program (joint : Bool) : A595Carried.InputProgram 6 where
  read := returned joint
  measurable := ((teaching_measurable joint).comp measurable_fst).add
    (Preparation.returned_measurable 0 false false)
  bound := 2
  bound_nonneg := by norm_num
  bounded := fun p ↦ (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤2)).mpr fun i ↦ by
    have ht := teaching_bounds joint p.1 i
    have hp := Preparation.returned_bounds (by norm_num : (0:ℝ)∈Icc 0 1) false false p i
    change ‖teaching joint p.1 i+Preparation.returned 0 false false p i‖ ≤ 2
    rw [Real.norm_eq_abs,abs_of_nonneg (add_nonneg ht.1 hp.1)]
    linarith [ht.2,supplement_bound p i]
  nonnegative := fun p i ↦ add_nonneg (teaching_bounds joint p.1 i).1
    (Preparation.returned_bounds (by norm_num : (0:ℝ)∈Icc 0 1) false false p i).1

def experiment {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω Coord)
    (hB : CompletedEquationGround B) (noise : ℝ) (hn : 0 < noise) (joint : Bool) :
    StateExperiment Ω 6 2 Unit Unit Coord :=
  A595Carried.episodeExperiment (mind scale noise) (Preparation.admitted (by norm_num [scale]) hn)
    B hB (program joint) (fun _ i hi ↦ by change i∉Preparation.data.sensed at hi;simp [Preparation.data] at hi)
    initial ⟨0,0,0,Preparation.horizon⟩ (fun _ ↦ noise) (fun _ ↦ hn) (by
      intro z _ c
      rw [Preparation.amplitude_eq]
      rcases c with c | (c | (c | c))
      · simp [PageFamily.matrix]
      · simp [PageFamily.matrix]
      · simp [PageFamily.matrix]
      · simpa [PageFamily.matrix] using sq_nonneg noise)

theorem initial_score (noise : ℝ) (c : Bool) (i : Fin 6) :
    (mind scale noise).reads.scores c initial i=
      if i=1 then 1/2 else if i=2 then 2/5 else 0 := by
  cases c <;> fin_cases i <;> norm_num [initial,Preparation.mind,
    A595Carried.Source.withOutput,A595Carried.Source.withAttention,A595Carried.Source.withGain,
    Preparation.scaledPresence,Preparation.pageDrive,Preparation.data,RationalMind.toInstance,
    PhysicalNativeReads.scores,physicalReadState,PageFamily.score,mindActivity,mindValue]

theorem initial_events (G : PhysicalGlobalData 6 2 Unit Unit) {noise : ℝ}
    (hi : G.state 0=initial.val) (hr : G.reads=(mind scale noise).reads)
    (H : ℝ≥0) (c : Bool) : ((G.native H c).search 0).event=some (0,1) := by
  have hz : G.realPath 0=initial := Subtype.ext hi
  apply RetellingSeparation.event_at_release _ (G.native H c).initial_release H.coe_nonneg 1
  · rw [hr,hz]
    cases c <;> norm_num [PhysicalNativeReads.guards,PhysicalNativeReads.scores,physicalReadState,
      Preparation.mind,A595Carried.Source.withOutput,A595Carried.Source.withAttention,
      A595Carried.Source.withGain,Preparation.scaledPresence,Preparation.pageDrive,
      Preparation.data,RationalMind.toInstance,initial,mindActivity,mindValue,PageFamily.score]
  · intro j hj _
    rw [hr,hz,initial_score,initial_score]
    simp only [hj,ite_false,ite_true]
    split_ifs <;> norm_num

variable {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω Coord) (hB : CompletedEquationGround B)
  (noise : ℝ) (hn : 0 < noise) (joint : Bool)

theorem actual_initial (z : Ω) :
    ((experiment B hB noise hn joint).supportHistory z).state 0=initial.val := physicalGlobal_state_zero _

theorem actual_input {z : Ω} (hz : (experiment B hB noise hn joint).own.data.toPhysicalNoiseData.Good z)
    {t : ℝ} (ht : t∈Ioc (0:ℝ) duration) :
    ((experiment B hB noise hn joint).supportHistory z).input t=teaching joint t := by
  let G := (experiment B hB noise hn joint).supportHistory z
  have he := initial_events G (actual_initial B hB noise hn joint z) (noise:=noise) rfl Preparation.horizon false
  have hpause : G.pause false=1 := by
    change (mind scale noise).pause false=1
    norm_num [Preparation.mind,A595Carried.Source.withOutput,A595Carried.Source.withAttention,
      A595Carried.Source.withGain,Preparation.scaledPresence,Preparation.pageDrive,
      RationalMind.toInstance,Preparation.data]
  rw [A595Carried.first_return G Preparation.horizon 1 he
    ⟨ht.1,by norm_num [Preparation.horizon];linarith [ht.2,show duration=(1/100000:ℝ) from rfl]⟩
    (by rw [hpause];norm_num [duration] at ht;linarith [ht.2])]
  change (if (experiment B hB noise hn joint).own.data.toPhysicalNoiseData.Good z then
    returned joint (t,A595Carried.firstRecord 1) else 0)=_
  simp only [hz,ite_true,returned]
  have hp : Preparation.returned 0 false false (t,A595Carried.firstRecord 1)=0 := by
    simp only [Preparation.returned,Preparation.pulseLabel,TaskPreparations.lastSlot,Preparation.first_count]
    have ht₁ : ¬(5:ℝ)⁻¹ ≤ t := by norm_num [duration] at ht;linarith [ht.2]
    simp [A595Carried.firstRecord,ht₁,Preparation.primary,Preparation.diagnostic]
  rw [hp,add_zero]

theorem actual_focus (z : Ω) {t : ℝ} (ht : t∈Icc (0:ℝ) duration) :
    ((experiment B hB noise hn joint).supportHistory z).pulse t=heldMode (some 1) := by
  let G := (experiment B hB noise hn joint).supportHistory z
  apply A595Carried.first_focus G Preparation.horizon 1
    (initial_events G (actual_initial B hB noise hn joint z) rfl Preparation.horizon true)
    ⟨ht.1,by norm_num [Preparation.horizon,duration] at ht ⊢;linarith [ht.2]⟩
  change t < (mind scale noise).pause true
  norm_num [Preparation.mind,A595Carried.Source.withOutput,A595Carried.Source.withAttention,
    A595Carried.Source.withGain,Preparation.scaledPresence,Preparation.pageDrive,
    RationalMind.toInstance,Preparation.data]
  norm_num [duration] at ht
  linarith [ht.2]

end
end MindFormal.A641Practice.Joint
