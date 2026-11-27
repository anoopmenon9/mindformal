import MindFormal.Example.A641Practice.PreparationFinite

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Practice.Recruitment
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
open Preparation (Coord State mind relationBank)

def scale : ℝ := 1/1000000
def duration : ℝ := 1/100000
def allowance : ℝ := 1/100000000
def background : Fin 6 → ℝ := ![0,0,0,0,1/10,1/10]
def initial : PhysicalState 6 2 Unit Unit :=
  ⟨fun c ↦ match c with
    | .inl (i,j) => if i=3 ∧ j=3 then 10 else 0
    | .inr (.inl i) => if i=0 ∨ i=1 then 1/2 else if i=3 then 1/5-duration else 0
    | .inr (.inr (.inl p)) => (Preparation.initial true).val (.inr (.inr (.inl p)))
    | .inr (.inr (.inr _)) => 0,
    by constructor <;> intro i <;> (try intro l) <;> fin_cases i <;>
      norm_num [mindActivity,mindTrace,duration]⟩

theorem initial_x (i : Fin 6) : mindActivity initial.val i=
    if i=0 ∨ i=1 then 1/2 else if i=3 then 1/5-duration else 0 := rfl
theorem initial_W (i j : Fin 6) : mindRelation initial.val i j=
    if i=3 ∧ j=3 then 10 else 0 := rfl

theorem initial_score (noise : ℝ) (c : Bool) (i : Fin 6) :
    (mind scale noise).reads.scores c initial i=
      if i=0 then 1/2+(1/20)*Real.tanh 1 else
        if i=1 then 1/2-(1/20)*Real.tanh 1 else if i=3 then 1/5-duration else 0 := by
  cases c <;> fin_cases i <;> norm_num [initial,duration,Preparation.mind,
    A595Carried.Source.withOutput,A595Carried.Source.withAttention,A595Carried.Source.withGain,
    Preparation.scaledPresence,Preparation.pageDrive,Preparation.data,RationalMind.toInstance,
    PhysicalNativeReads.scores,physicalReadState,PageFamily.score,Preparation.initial,
    Preparation.favored,mindActivity,mindValue] <;> ring

theorem initial_events (G : PhysicalGlobalData 6 2 Unit Unit) {noise : ℝ}
    (hi : G.state 0=initial.val) (hr : G.reads=(mind scale noise).reads)
    (H : ℝ≥0) (c : Bool) : ((G.native H c).search 0).event=some (0,0) := by
  have hz : G.realPath 0=initial := Subtype.ext hi
  apply RetellingSeparation.event_at_release _ (G.native H c).initial_release H.coe_nonneg 0
  · rw [hr,hz]
    have h := Preparation.initial_guard scale noise true c
    cases c <;> convert h using 1 <;> rfl
  · intro j hj _
    rw [hr,hz,initial_score,initial_score]
    simp only [hj,ite_false,ite_true]
    split_ifs <;> norm_num only [duration] <;> linarith [Preparation.tanh_one_pos]

def returned (p : ℝ × FiniteActionHistory (Fin 6)) : Fin 6 → ℝ :=
  background+Preparation.returned 0 false false p

def program : A595Carried.InputProgram 6 where
  read := returned
  measurable := measurable_const.add (Preparation.returned_measurable 0 false false)
  bound := 1
  bound_nonneg := by norm_num
  bounded := fun p ↦ (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤1)).mpr fun i ↦ by
    have hb := Preparation.returned_bounds (by norm_num : (0:ℝ)∈Icc 0 1) false false p i
    change ‖background i+Preparation.returned 0 false false p i‖ ≤ 1
    have hp : Preparation.returned 0 false false p i ≤ 1/5 := by
      by_cases hi : i.val < 4
      · rw [Preparation.returned_core 0 false false p i hi]
        norm_num [Preparation.diagnostic]
      · have he : i=4 ∨ i=5 := by omega
        rcases he with rfl | rfl
        · exact le_trans (le_abs_self _) (by
            simpa using Preparation.returned_primary (by norm_num : (0:ℝ)∈Icc 0 1) false false p 0)
        · exact le_trans (le_abs_self _) (by
            simpa using Preparation.returned_primary (by norm_num : (0:ℝ)∈Icc 0 1) false false p 1)
    rw [Real.norm_eq_abs,abs_of_nonneg (add_nonneg (by fin_cases i <;> norm_num [background]) hb.1)]
    have hx : background i ≤ 1/10 := by fin_cases i <;> norm_num [background]
    linarith
  nonnegative := fun p i ↦ add_nonneg (by fin_cases i <;> norm_num [background])
    (Preparation.returned_bounds (by norm_num : (0:ℝ)∈Icc 0 1) false false p i).1

def experiment {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω Coord)
    (hB : CompletedEquationGround B) (noise : ℝ) (hn : 0 < noise) :
    StateExperiment Ω 6 2 Unit Unit Coord :=
  A595Carried.episodeExperiment (mind scale noise) (Preparation.admitted (by norm_num [scale]) hn)
    B hB program (fun _ i hi ↦ by change i∉Preparation.data.sensed at hi;simp [Preparation.data] at hi)
    initial ⟨0,0,0,Preparation.horizon⟩ (fun _ ↦ noise) (fun _ ↦ hn) (by
      intro z _ c
      rw [Preparation.amplitude_eq]
      rcases c with c | (c | (c | c))
      · simp [PageFamily.matrix]
      · simp [PageFamily.matrix]
      · simp [PageFamily.matrix]
      · simpa [PageFamily.matrix] using sq_nonneg noise)

variable {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω Coord) (hB : CompletedEquationGround B)
  (noise : ℝ) (hn : 0 < noise)

theorem actual_initial (z : Ω) : ((experiment B hB noise hn).supportHistory z).state 0=initial.val :=
  physicalGlobal_state_zero _

theorem actual_input {z : Ω} (hz : (experiment B hB noise hn).own.data.toPhysicalNoiseData.Good z)
    {t : ℝ} (ht : t∈Ioc (0:ℝ) duration) :
    ((experiment B hB noise hn).supportHistory z).input t=background := by
  let G := (experiment B hB noise hn).supportHistory z
  have he := initial_events G (actual_initial B hB noise hn z) (noise:=noise) rfl Preparation.horizon false
  have hpause : G.pause false=1 := by
    change (mind scale noise).pause false=1
    norm_num [Preparation.mind,A595Carried.Source.withOutput,A595Carried.Source.withAttention,
      A595Carried.Source.withGain,Preparation.scaledPresence,Preparation.pageDrive,
      RationalMind.toInstance,Preparation.data]
  rw [A595Carried.first_return G Preparation.horizon 0 he
    ⟨ht.1,by norm_num [Preparation.horizon];linarith [ht.2,show duration=(1/100000:ℝ) from rfl]⟩
    (by rw [hpause];norm_num [duration] at ht;linarith [ht.2])]
  change (if (experiment B hB noise hn).own.data.toPhysicalNoiseData.Good z then
    returned (t,A595Carried.firstRecord 0) else 0)=_
  simp only [hz,ite_true,returned]
  have hp : Preparation.returned 0 false false (t,A595Carried.firstRecord 0)=0 := by
    simp only [Preparation.returned,Preparation.pulseLabel,TaskPreparations.lastSlot,Preparation.first_count]
    have ht₁ : ¬(5:ℝ)⁻¹ ≤ t := by norm_num [duration] at ht;linarith [ht.2]
    simp [A595Carried.firstRecord,ht₁,Preparation.primary,Preparation.diagnostic]
  rw [hp,add_zero]

end
end MindFormal.A641Practice.Recruitment
