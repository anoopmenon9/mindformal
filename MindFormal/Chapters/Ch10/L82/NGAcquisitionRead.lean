import MindFormal.Chapters.Ch10.L82.NGFiniteAcquisition

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

/-! Separate probability reads and received checking returns for the
constructed NG1 acquisition prefix. The negative candidate's activity,
score and action are distinct events. The native record is still the
single initial check, so no mentioned-card completion is claimed. -/
namespace MindFormal.Logic.L82.NG1
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A coordinate of the actual physical state is measurable. The saved
primitive-data adaptation theorem, rather than a measurable solver premise,
supplies this fact, including the common null-set extension. -/
theorem own_coordinate_measurable (E : StateExperiment Ω 6 2 Unit Unit Coord)
    (t : ℝ) (c : Coord) :
    Measurable (fun ω ↦ (E.supportHistory ω).state t c) := by
  let S := E.own.data.toPhysicalNoiseData
  have hp := (physicalBrownian_adapted_stopping S).1 t.toNNReal
  have hm := hp.mono (S.filtration.le t.toNNReal) le_rfl
  exact (measurable_pi_apply c).comp (measurable_subtype_coe.comp hm)

theorem acquired_awareness_measurable (ε : ℝ) (hε : 0 < ε) (duration : ℝ)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (t : ℝ)
    (i : Content) :
    MeasurableSet {ω | (1/5:ℝ)≤
      ((acquiredExperiment ε hε duration G hG).supportHistory ω).x t i} := by
  exact measurableSet_le measurable_const
    (own_coordinate_measurable _ t (.inr (.inl i)))

theorem acquired_link_measurable (ε : ℝ) (hε : 0 < ε) (duration : ℝ)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    MeasurableSet {ω | ((acquiredExperiment ε hε duration G hG).supportHistory ω).W
      (constructionHorizon ε hε duration) thought negativeWord<0} := by
  exact measurableSet_lt
    (own_coordinate_measurable _ _ (.inl (thought,negativeWord))) measurable_const

/-- The acquired link has high probability of being negative at use.
This is a finite own-noise conclusion; no sign of an individual innovation
and no infinite retention conclusion is asserted. -/
theorem acquired_link_probability (ε : ℝ) (hε : 0 < ε)
    (duration : ℝ) (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    (99/100:ℝ)<G.μ.real {ω |
      ((acquiredExperiment ε hε duration G hG).supportHistory ω).W
        (constructionHorizon ε hε duration) thought negativeWord<0} := by
  let := G.probability
  obtain ⟨good,_,hp,hgood⟩ := construction_event ε hε duration G hG
  apply hp.trans_le (measureReal_mono ?_)
  intro ω hω
  exact acquired_link_negative ε hε duration G hG ω ((hgood ω hω).2
    ⟨constructionHorizon ε hε duration,(constructionHorizon ε hε duration).coe_nonneg,
      le_rfl⟩)

/-- Awareness of Q and nonawareness of NQ are bounded separately at
every read in the same interval, using D7's equality-on convention. -/
theorem acquired_awareness_probabilities (ε : ℝ) (hε : 0 < ε) (hsmall : ε≤1/10)
    (duration : ℝ) (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (t : HorizonTime (constructionHorizon ε hε duration:ℝ)) :
    let E := acquiredExperiment ε hε duration G hG
    (99/100:ℝ)<G.μ.real {ω | (1/5:ℝ)≤(E.supportHistory ω).x t thought} ∧
      G.μ.real {ω | (1/5:ℝ)≤(E.supportHistory ω).x t negativeThought}<1/100 := by
  dsimp only
  let := G.probability
  obtain ⟨good,hm,hp,hgood⟩ := finite_acquisition ε hε hsmall duration G hG
  constructor
  · exact hp.trans_le (measureReal_mono fun ω hω ↦ ((hgood ω hω).2.1 t).1.le)
  · have hc := probReal_add_probReal_compl (μ := G.μ) hm
    have hs : {ω | (1/5:ℝ)≤
        ((acquiredExperiment ε hε duration G hG).supportHistory ω).x t negativeThought}
        ⊆ goodᶜ := by
      intro ω hω hg
      exact (not_le.mpr ((hgood ω hg).2.1 t).2.1) hω
    have hb := measureReal_mono hs (μ := G.μ)
    linarith

/-- No negative act occurs on any stream before the refractory release.
This stronger prefix fact does not claim exclusion on later response races. -/
theorem acquired_no_act_probability (ε : ℝ) (hε : 0 < ε) (duration : ℝ)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    let E := acquiredExperiment ε hε duration G hG
    let H := constructionHorizon ε hε duration
    G.μ.real {ω | ∃ k s,(((E.supportHistory ω).native H false).search k).event=
      some (s,negativeThought)}=0 := by
  dsimp only
  have he : {ω | ∃ k s,
      ((((acquiredExperiment ε hε duration G hG).supportHistory ω).native
        (constructionHorizon ε hε duration) false).search k).event=
          some (s,negativeThought)}=∅ := by
    ext ω
    constructor
    · rintro ⟨k,s,hs⟩
      exact False.elim (acquired_no_negative_act ε hε duration G hG ω k s hs)
    · intro h
      cases h
  rw [he]
  simp

/-- The actual check's received return is nonzero at positive times,
and the world still withholds presentation from both Q and NQ. -/
theorem acquired_return_inputs (ε : ℝ) (hε : 0 < ε) (duration : ℝ)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (ω : Ω)
    (hω : (acquiredExperiment ε hε duration G hG).own.data.toPhysicalNoiseData.Good ω)
    (t : ℝ) (ht : t ∈ Ioc 0 (constructionHorizon ε hε duration:ℝ))
    (hd : t<duration) :
    let P := (acquiredExperiment ε hε duration G hG).supportHistory ω
    P.input t negativeWord=1+ε ∧ P.input t donePort=ε ∧
      P.input t thought=0 ∧ P.input t negativeThought=0 := by
  dsimp only
  have hH : (constructionHorizon ε hε duration:ℝ)<1/5 := by
    linarith [constructionHorizon_small ε hε duration]
  have hi := quiet_short_input ε hε _ (constructionNoise_positive ε hε duration)
    G hG (constructionHorizon ε hε duration) hH duration ω hω t ⟨ht.1.le,ht.2⟩
  change ((acquiredExperiment ε hε duration G hG).supportHistory ω).input t=
    (omissionReference ε hε duration).input t at hi
  rw [hi,
    reference_short_input ε hε (constructionHorizon ε hε duration) hH
      0 1 duration t ⟨ht.1.le,ht.2⟩]
  have hs : stage 0 1 t=1 := by
    have ht1 : t<1 := by linarith [ht.2]
    simp [stage,not_lt.mpr ht.1.le,ht1]
  simp only [input,hs,single_mark ht.1 hd]
  norm_num [presentation,returnInput,negativeWord,donePort,thought,
    negativeThought,checkPort,token]

set_option maxHeartbeats 800000 in
-- The event is definitionally the same completed own-run construction as
-- in the reference transfer, and unfolding its fields is comparatively large.
/-- On one measurable high-mass event, the finite acquired link, lexical
support, all three negative-candidate exclusions and input-changing check
return coexist. The return lifetime is selected before the experiment. -/
theorem acquired_joint_read (ε : ℝ) (hε : 0 < ε) (hsmall : ε≤1/10)
    (duration : ℝ) (hd : (constructionHorizon ε hε duration:ℝ)<duration)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    let E := acquiredExperiment ε hε duration G hG
    let H := constructionHorizon ε hε duration
    ∃ good : Set Ω,MeasurableSet good ∧ (99/100:ℝ)<G.μ.real good ∧
      ∀ ω ∈ good,
        (E.supportHistory ω).W H thought negativeWord<0 ∧
        (∀ t : HorizonTime (H:ℝ),
          (1/5:ℝ)<(E.supportHistory ω).x t thought ∧
          (E.supportHistory ω).x t negativeThought<1/5 ∧
          (mind ε hε).reads.output
            (physicalReadState negativeThought ((E.supportHistory ω).realPath t))<3/5 ∧
          0<(E.supportHistory ω).W t thought token*(E.supportHistory ω).x t token) ∧
        (∀ t ∈ Ioc 0 (H:ℝ),
          (E.supportHistory ω).input t negativeWord=1+ε ∧
          (E.supportHistory ω).input t donePort=ε ∧
          (E.supportHistory ω).input t thought=0 ∧
          (E.supportHistory ω).input t negativeThought=0) := by
  dsimp only
  obtain ⟨good,hm,hp,hgood⟩ := construction_event ε hε duration G hG
  refine ⟨good,hm,hp,fun ω hω ↦ ⟨?_,?_,?_⟩⟩
  · exact acquired_link_negative ε hε duration G hG ω ((hgood ω hω).2
      ⟨constructionHorizon ε hε duration,(constructionHorizon ε hε duration).coe_nonneg,
        le_rfl⟩)
  · intro t
    exact acquired_read_margins ε hε hsmall duration G hG ω t ((hgood ω hω).2 t)
  · intro t ht
    exact acquired_return_inputs ε hε duration G hG ω (hgood ω hω).1 t ht
      (ht.2.trans_lt hd)

end
end MindFormal.Logic.L82.NG1
