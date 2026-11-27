import MindFormal.Chapters.Ch10.L82.NGInformativeWorld

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

/-! The informative check is observed before its actual return expires.
The complete own-noise observation law is measurable, including the
null-set extension, both native clocks and the received answer ports. -/
namespace MindFormal.Logic.L82.NG1
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.propDecidable

def informativeHorizon (ε : ℝ) (hε : 0<ε) : ℝ≥0 :=
  constructionHorizon ε hε informativeDuration

theorem informativeHorizon_small (ε : ℝ) (hε : 0<ε) :
    (informativeHorizon ε hε:ℝ)<1/5 := by
  change (constructionHorizon ε hε informativeDuration:ℝ)<1/5
  linarith [constructionHorizon_small ε hε informativeDuration]

def probeTime (ε : ℝ) (hε : 0<ε) : ℝ :=
  min ((informativeHorizon ε hε:ℝ)/2) (informativeDuration/2)

theorem probeTime_positive (ε : ℝ) (hε : 0<ε) : 0<probeTime ε hε := by
  apply lt_min
  · exact div_pos (constructionHorizon_positive ε hε informativeDuration) (by norm_num)
  · norm_num [informativeDuration]

theorem probeTime_mem (ε : ℝ) (hε : 0<ε) :
    probeTime ε hε ∈ Icc 0 (informativeHorizon ε hε:ℝ) := by
  refine ⟨(probeTime_positive ε hε).le,?_⟩
  have h := min_le_left ((informativeHorizon ε hε:ℝ)/2) (informativeDuration/2)
  dsimp only [probeTime]
  linarith [(informativeHorizon ε hε).coe_nonneg]

theorem probeTime_before_expiry (ε : ℝ) (hε : 0<ε) :
    probeTime ε hε < informativeDuration := by
  have h := min_le_right ((informativeHorizon ε hε:ℝ)/2) (informativeDuration/2)
  dsimp only [probeTime]
  norm_num [informativeDuration] at *

def probe (ε : ℝ) (hε : 0<ε) : HorizonTime (informativeHorizon ε hε:ℝ) :=
  ⟨probeTime ε hε,probeTime_mem ε hε⟩

variable {Ω : Type*} [MeasurableSpace Ω]

theorem informative_input_eq_ite (answer : Bool) (ε : ℝ) (hε : 0<ε)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (t : HorizonTime (informativeHorizon ε hε:ℝ)) (ω : Ω) :
    let E := informativeExperiment answer ε hε G hG
    (E.supportHistory ω).input t=
      if E.own.data.toPhysicalNoiseData.Good ω then
        codedInput answer ε informativeDuration t (actionPast t singleCheck) else 0 := by
  dsimp only
  by_cases hω : (informativeExperiment answer ε hε G hG).own.data.toPhysicalNoiseData.Good ω
  · rw [ite_eq_left hω]
    exact informative_input answer ε hε G hG (informativeHorizon ε hε)
      (informativeHorizon_small ε hε) ω hω t t.property
  · rw [ite_eq_right hω]
    unfold PhysicalGlobalData.input
    change (if (informativeExperiment answer ε hε G hG).own.data.toPhysicalNoiseData.Good ω
      then _ else 0)=0
    rw [ite_eq_right hω]

theorem informative_input_measurable (answer : Bool) (ε : ℝ) (hε : 0<ε)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (t : HorizonTime (informativeHorizon ε hε:ℝ)) :
    Measurable (fun ω ↦ ((informativeExperiment answer ε hε G hG).supportHistory ω).input t) := by
  let S := (informativeExperiment answer ε hε G hG).own.data.toPhysicalNoiseData
  have hm : MeasurableSet {ω | S.Good ω} :=
    (S.filtration.le 0) _ (physicalBrownian_good_measurable S)
  have hi : Measurable (fun ω : Ω ↦ if S.Good ω then
      codedInput answer ε informativeDuration t (actionPast t singleCheck) else (0:Content → ℝ)) :=
    measurable_const.ite hm measurable_const
  convert hi using 1
  funext ω
  exact informative_input_eq_ite answer ε hε G hG t ω

theorem informative_focus_measurable (answer : Bool) (ε : ℝ) (hε : 0<ε)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (t : HorizonTime (informativeHorizon ε hε:ℝ)) :
    Measurable (fun ω ↦ ((informativeExperiment answer ε hε G hG).supportHistory ω).pulse t) := by
  have he : (fun ω ↦ ((informativeExperiment answer ε hε G hG).supportHistory ω).pulse t)=
      (fun _ : Ω ↦ fun i ↦ if i=checkPort then (1:ℝ) else 0) := by
    funext ω i
    exact short_focus ε hε _ rfl rfl rfl (informativeHorizon ε hε)
      (informativeHorizon_small ε hε) t t.property i
  rw [he]
  exact measurable_const

theorem informative_release_one (answer : Bool) (ε : ℝ) (hε : 0<ε)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (ω : Ω) (c : Bool) :
    let E := informativeExperiment answer ε hε G hG
    ((E.supportHistory ω).native (informativeHorizon ε hε) c).release 1=1/5 := by
  dsimp only
  have hi := informative_initial_check answer ε hε G hG (informativeHorizon ε hε) ω c
  have hr := (((informativeExperiment answer ε hε G hG).supportHistory ω).native
    (informativeHorizon ε hε) c).next_release 0 0 checkPort hi
  have hpause : ((informativeExperiment answer ε hε G hG).supportHistory ω).pause c=
      (1/5:ℝ) := by cases c <;> rfl
  simpa only [Nat.zero_add,zero_add,hpause] using hr

theorem informative_observation_measurable (answer : Bool) (ε : ℝ) (hε : 0<ε)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    Measurable (observation (informativeExperiment answer ε hε G hG)
      (informativeHorizon ε hε)) := by
  let E := informativeExperiment answer ε hε G hG
  let H := informativeHorizon ε hε
  have hs : Measurable (fun ω ↦ fun t : HorizonTime (H:ℝ) ↦
      (E.supportHistory ω).state t) :=
    Measurable.of_eval fun t ↦ Measurable.of_eval fun c ↦ own_coordinate_measurable E t c
  have hu : Measurable (fun ω ↦ fun t : HorizonTime (H:ℝ) ↦
      (E.supportHistory ω).input t) :=
    Measurable.of_eval fun t ↦ informative_input_measurable answer ε hε G hG t
  have hq : Measurable (fun ω ↦ fun t : HorizonTime (H:ℝ) ↦
      (E.supportHistory ω).pulse t) :=
    Measurable.of_eval fun t ↦ informative_focus_measurable answer ε hε G hG t
  have hy : Measurable (fun ω ↦ fun c t ↦
      E.mind.reads.scores c ((E.supportHistory ω).realPath (t : HorizonTime (H:ℝ)))) :=
    Measurable.of_eval fun c ↦ Measurable.of_eval fun t ↦
      Measurable.of_eval fun i ↦ own_score_measurable E t c i
  have hg : Measurable (fun ω ↦ fun c t ↦
      E.mind.reads.guards c ((E.supportHistory ω).realPath (t : HorizonTime (H:ℝ)))) :=
    Measurable.of_eval fun c ↦ Measurable.of_eval fun t ↦
      Measurable.of_eval fun i ↦ own_guard_measurable E t c i
  have ha : Measurable (fun ω ↦ fun c k ↦ E.supportRecord H c k ω) :=
    Measurable.of_eval fun c ↦ Measurable.of_eval (E.support_record_measurable H c)
  have hr : Measurable (fun ω ↦ fun c ↦ ((E.supportHistory ω).native H c).release 1) := by
    apply Measurable.of_eval
    intro c
    convert (measurable_const (a := (1/5:ℝ))) using 1
    funext ω
    exact informative_release_one answer ε hε G hG ω c
  have hp : Measurable (fun ω ↦ fun c ↦ (E.supportHistory ω).pause c) := by
    have he : (fun ω ↦ fun c ↦ (E.supportHistory ω).pause c)=
        (fun _ : Ω ↦ fun _ : Bool ↦ (1/5:ℝ)) := by
      funext ω c
      cases c <;> rfl
    rw [he]
    exact measurable_const
  exact hs.prodMk (hu.prodMk (hq.prodMk (hy.prodMk (hg.prodMk (ha.prodMk (hr.prodMk hp))))))

/-- The opposite answer-port returns are derived on the original
ground's common full-measure event, after a check and before expiration. -/
theorem informative_received_answer (answer : Bool) (ε : ℝ) (hε : 0<ε)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (ω : Ω)
    (hω : (informativeExperiment answer ε hε G hG).own.data.toPhysicalNoiseData.Good ω) :
    let P := (informativeExperiment answer ε hε G hG).supportHistory ω
    P.input (probeTime ε hε) thought=(if answer then ε else 0) ∧
      P.input (probeTime ε hε) negativeThought=(if answer then 0 else ε) := by
  dsimp only
  rw [informative_input answer ε hε G hG (informativeHorizon ε hε)
    (informativeHorizon_small ε hε) ω hω
      (probeTime ε hε) (probeTime_mem ε hε)]
  have ht1 : probeTime ε hε<1 := by
    have := probeTime_before_expiry ε hε
    norm_num [informativeDuration] at this
    linarith
  have hs : stage 0 1 (probeTime ε hε)=1 := by
    simp [stage,not_lt.mpr (probeTime_positive ε hε).le,ht1]
  simp only [codedInput,input,hs]
  rw [single_mark (probeTime_positive ε hε) (probeTime_before_expiry ε hε)]
  cases answer <;>
    norm_num [presentation,returnInput,portMap,selectedPort,
      thought,negativeThought,donePort,checkPort,token,negativeWord]

end
end MindFormal.Logic.L82.NG1
