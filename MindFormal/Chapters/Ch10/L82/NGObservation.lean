import MindFormal.Chapters.Ch10.L82.NGPoolBudget
import MindFormal.Chapters.Ch10.L79Information

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

/-! A complete finite observation on the constructed checking prefix.
Every state coordinate, received input, focus, both native scores/guards,
both retained event records, active releases and pauses is included.
Measurability is proved from the actual own-run construction. -/
namespace MindFormal.Logic.L82.NG1
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω]

theorem own_realPath_measurable (E : StateExperiment Ω 6 2 Unit Unit Coord) (t : ℝ) :
    Measurable (fun ω ↦ (E.supportHistory ω).realPath t) := by
  let S := E.own.data.toPhysicalNoiseData
  exact ((physicalBrownian_adapted_stopping S).1 t.toNNReal).mono
    (S.filtration.le t.toNNReal) le_rfl

theorem own_score_measurable (E : StateExperiment Ω 6 2 Unit Unit Coord)
    (t : ℝ) (c : Bool) (i : Content) :
    Measurable (fun ω ↦ E.mind.reads.scores c ((E.supportHistory ω).realPath t) i) :=
  (measurable_pi_apply i).comp
    ((E.mind.reads.scores c).measurable.comp (own_realPath_measurable E t))

theorem own_guard_measurable (E : StateExperiment Ω 6 2 Unit Unit Coord)
    (t : ℝ) (c : Bool) (i : Content) :
    Measurable (fun ω ↦ E.mind.reads.guards c ((E.supportHistory ω).realPath t) i) :=
  (measurable_pi_apply i).comp
    ((E.mind.reads.guards c).measurable.comp (own_realPath_measurable E t))

/-- The input still reads the checking return. On the common null
extension its zero value is identified as well, rather than discarded. -/
theorem acquired_input_eq_ite (ε : ℝ) (hε : 0 < ε) (duration : ℝ)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (t : HorizonTime (constructionHorizon ε hε duration:ℝ)) (ω : Ω) :
    let E := acquiredExperiment ε hε duration G hG
    (E.supportHistory ω).input t=
      if E.own.data.toPhysicalNoiseData.Good ω then
        (omissionReference ε hε duration).input t else 0 := by
  dsimp only
  by_cases hω : (acquiredExperiment ε hε duration G hG).own.data.toPhysicalNoiseData.Good ω
  · rw [ite_eq_left hω]
    have hH : (constructionHorizon ε hε duration:ℝ)<1/5 := by
      linarith [constructionHorizon_small ε hε duration]
    exact quiet_short_input ε hε _ (constructionNoise_positive ε hε duration)
      G hG (constructionHorizon ε hε duration) hH duration ω hω t t.property
  · rw [ite_eq_right hω]
    unfold PhysicalGlobalData.input
    change (if (acquiredExperiment ε hε duration G hG).own.data.toPhysicalNoiseData.Good ω
      then _ else 0)=0
    rw [ite_eq_right hω]

theorem acquired_input_measurable (ε : ℝ) (hε : 0 < ε) (duration : ℝ)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (t : HorizonTime (constructionHorizon ε hε duration:ℝ)) :
    Measurable (fun ω ↦ ((acquiredExperiment ε hε duration G hG).supportHistory ω).input t) := by
  let S := (acquiredExperiment ε hε duration G hG).own.data.toPhysicalNoiseData
  have hm : MeasurableSet {ω | S.Good ω} :=
    (S.filtration.le 0) _ (physicalBrownian_good_measurable S)
  have hi : Measurable (fun ω : Ω ↦ if S.Good ω then
      (omissionReference ε hε duration).input t else (0:Content → ℝ)) :=
    measurable_const.ite hm measurable_const
  convert hi using 1
  funext ω
  exact acquired_input_eq_ite ε hε duration G hG t ω

theorem acquired_focus_measurable (ε : ℝ) (hε : 0 < ε) (duration : ℝ)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (t : HorizonTime (constructionHorizon ε hε duration:ℝ)) :
    Measurable (fun ω ↦ ((acquiredExperiment ε hε duration G hG).supportHistory ω).pulse t) := by
  have hH : (constructionHorizon ε hε duration:ℝ)<1/5 := by
    linarith [constructionHorizon_small ε hε duration]
  convert (measurable_const (a := (omissionReference ε hε duration).pulse t)) using 1
  funext ω
  exact quiet_short_mode ε hε _ (constructionNoise_positive ε hε duration)
    G hG (constructionHorizon ε hε duration) hH duration ω t t.property

theorem acquired_release_one (ε : ℝ) (hε : 0 < ε) (duration : ℝ)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (ω : Ω) (c : Bool) :
    let E := acquiredExperiment ε hε duration G hG
    ((E.supportHistory ω).native (constructionHorizon ε hε duration) c).release 1=1/5 := by
  dsimp only
  have hi := quiet_initial_event ε hε _ (constructionNoise_positive ε hε duration)
    G hG (constructionHorizon ε hε duration) duration ω c
  have hr := (((acquiredExperiment ε hε duration G hG).supportHistory ω).native
    (constructionHorizon ε hε duration) c).next_release 0 0 checkPort hi
  have hpause : ((acquiredExperiment ε hε duration G hG).supportHistory ω).pause c=
      (1/5:ℝ) := by cases c <;> rfl
  simpa only [Nat.zero_add,zero_add,hpause] using hr

/-- A product of full finite functions uses the product measurable
structure. No finite sampling of the continuous state or input is substituted
for the complete record. Unused post-deferral releases are not observations. -/
abbrev Observation (H : ℝ≥0) :=
  (HorizonTime (H:ℝ) → Coord → ℝ) ×
  (HorizonTime (H:ℝ) → Content → ℝ) ×
  (HorizonTime (H:ℝ) → Content → ℝ) ×
  (Bool → HorizonTime (H:ℝ) → Content → ℝ) ×
  (Bool → HorizonTime (H:ℝ) → Content → ℝ) ×
  (Bool → ℕ → ActionSlot Content) × (Bool → ℝ) × (Bool → ℝ)

def observation (E : StateExperiment Ω 6 2 Unit Unit Coord) (H : ℝ≥0)
    (ω : Ω) : Observation H :=
  (fun t ↦ (E.supportHistory ω).state t,
   fun t ↦ (E.supportHistory ω).input t,
   fun t ↦ (E.supportHistory ω).pulse t,
   fun c t ↦ E.mind.reads.scores c ((E.supportHistory ω).realPath t),
   fun c t ↦ E.mind.reads.guards c ((E.supportHistory ω).realPath t),
   fun c k ↦ E.supportRecord H c k ω,
   fun c ↦ ((E.supportHistory ω).native H c).release 1,
   fun c ↦ (E.supportHistory ω).pause c)

theorem acquired_observation_measurable (ε : ℝ) (hε : 0 < ε) (duration : ℝ)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    Measurable (observation (acquiredExperiment ε hε duration G hG)
      (constructionHorizon ε hε duration)) := by
  let E := acquiredExperiment ε hε duration G hG
  let H := constructionHorizon ε hε duration
  have hs : Measurable (fun ω ↦ fun t : HorizonTime (H:ℝ) ↦
      (E.supportHistory ω).state t) :=
    Measurable.of_eval fun t ↦ Measurable.of_eval fun c ↦ own_coordinate_measurable E t c
  have hu : Measurable (fun ω ↦ fun t : HorizonTime (H:ℝ) ↦
      (E.supportHistory ω).input t) :=
    Measurable.of_eval fun t ↦ acquired_input_measurable ε hε duration G hG t
  have hq : Measurable (fun ω ↦ fun t : HorizonTime (H:ℝ) ↦
      (E.supportHistory ω).pulse t) :=
    Measurable.of_eval fun t ↦ acquired_focus_measurable ε hε duration G hG t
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
    exact acquired_release_one ε hε duration G hG ω c
  have hp : Measurable (fun ω ↦ fun c ↦ (E.supportHistory ω).pause c) := by
    have he : (fun ω ↦ fun c ↦ (E.supportHistory ω).pause c)=
        (fun _ : Ω ↦ fun _ : Bool ↦ (1/5:ℝ)) := by
      funext ω c
      cases c <;> rfl
    rw [he]
    exact measurable_const
  exact hs.prodMk (hu.prodMk (hq.prodMk (hy.prodMk (hg.prodMk (ha.prodMk (hr.prodMk hp))))))

/-- The active pending release is fixed by the actual first check on
both clocks; all later slots are empty before it. Thus the observed release
is the live refractory state, not a manually imposed event calendar. -/
theorem acquired_complete_prefix_records (ε : ℝ) (hε : 0 < ε) (duration : ℝ)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (ω : Ω) :
    let E := acquiredExperiment ε hε duration G hG
    let H := constructionHorizon ε hε duration
    ∀ c,E.supportRecord H c 0 ω=(0,Sum.inl checkPort) ∧
      (∀ k,E.supportRecord H c (k+1) ω=emptyActionSlot Content) ∧
      ((E.supportHistory ω).native H c).release 1=1/5 := by
  dsimp only
  intro c
  have hH : (constructionHorizon ε hε duration:ℝ)<1/5 := by
    linarith [constructionHorizon_small ε hε duration]
  refine ⟨?_,?_,acquired_release_one ε hε duration G hG ω c⟩
  · rw [StateExperiment.support_record_eq]
    have hi := quiet_initial_event ε hε _ (constructionNoise_positive ε hε duration)
      G hG (constructionHorizon ε hε duration) duration ω c
    change ((((acquiredExperiment ε hε duration G hG).supportHistory ω).native
      (constructionHorizon ε hε duration) c).search 0).event=some (0,checkPort) at hi
    rw [hi]
    rfl
  · intro k
    rw [StateExperiment.support_record_eq,
      short_native_none ε hε _ rfl rfl rfl (constructionHorizon ε hε duration) hH c k]
    rfl

end
end MindFormal.Logic.L82.NG1
