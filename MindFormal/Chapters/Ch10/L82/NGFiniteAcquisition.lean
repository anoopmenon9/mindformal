import MindFormal.Chapters.Ch10.L82.NGNoiseBudget

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

/-! A completed finite noisy inhibitory-acquisition witness, with
separate positive-thought awareness, negative-candidate nonawareness and
negative-output exclusion. It is a prefix witness for NG1, not the later
completed mentioned-card experiment. -/
namespace MindFormal.Logic.L82.NG1
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

def acquiredExperiment (ε : ℝ) (hε : 0 < ε) (duration : ℝ)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :=
  quietExperiment ε hε (constructionNoise ε hε duration)
    (constructionNoise_positive ε hε duration) G hG
    (constructionHorizon ε hε duration) duration

theorem acquired_start (ε : ℝ) (hε : 0 < ε) (duration : ℝ)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (ω : Ω) :
    let P := (acquiredExperiment ε hε duration G hG).supportHistory ω
    P.W 0 thought negativeWord=0 ∧ P.x 0 negativeThought=0 ∧
      (∀ b a,P.v 0 negativeThought b a=0) := by
  dsimp only
  have hs := quiet_start ε hε _ (constructionNoise_positive ε hε duration)
    G hG (constructionHorizon ε hε duration) duration ω
  change ((acquiredExperiment ε hε duration G hG).supportHistory ω).state 0=start.val at hs
  refine ⟨?_,?_,?_⟩
  · unfold PhysicalGlobalData.W
    rw [hs]
    exact tested_link_zero
  · unfold PhysicalGlobalData.x
    rw [hs]
    exact negative_start.1
  · intro b a
    unfold PhysicalGlobalData.v
    rw [hs]
    exact negative_start.2.1 b a

/-- All 54 positive innovations belong to this same construction, not
to a comparison experiment with different drift or start. -/
theorem acquired_required_rows (ε : ℝ) (hε : 0 < ε) (duration : ℝ)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (z : InstanceArguments 6 2 Unit Unit) :
    let I := (acquiredExperiment ε hε duration G hG).mind
    (∀ i j,0<I.amplitude z (.inl (i,j)) (.inl (i,j))) ∧
    (∀ i,0<I.amplitude z (.inr (.inl i)) (.inr (.inl i))) ∧
    (∀ i b a,0<I.amplitude z (.inr (.inr (.inl (i,b,a))))
      (.inr (.inr (.inl (i,b,a))))) := by
  have hp := quiet_required_rows ε hε _ (constructionNoise_positive ε hε duration) z
  exact ⟨hp.1,hp.2.1,hp.2.2.1⟩

theorem acquired_coordinate_bound (ε : ℝ) (hε : 0 < ε) (duration : ℝ)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (ω : Ω) (t : HorizonTime (constructionHorizon ε hε duration:ℝ))
    (h : ‖((acquiredExperiment ε hε duration G hG).supportHistory ω).state t-
      (reference ε hε 0 1 duration (constructionHorizon ε hε duration)).path t‖ ≤
        constructionTolerance ε hε duration/2) (c : Coord) :
    |((acquiredExperiment ε hε duration G hG).supportHistory ω).state t c-
      (omissionReference ε hε duration).state t c| ≤
        constructionTolerance ε hε duration/2 := by
  have hc := (norm_le_pi_norm
    (((acquiredExperiment ε hε duration G hG).supportHistory ω).state t-
      (reference ε hε 0 1 duration (constructionHorizon ε hε duration)).path t) c).trans h
  rw [reference_state] at hc
  simpa only [Pi.sub_apply,Real.norm_eq_abs] using hc

theorem acquired_read_margins (ε : ℝ) (hε : 0 < ε) (hsmall : ε≤1/10)
    (duration : ℝ) (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (ω : Ω) (t : HorizonTime (constructionHorizon ε hε duration:ℝ))
    (h : ‖((acquiredExperiment ε hε duration G hG).supportHistory ω).state t-
      (reference ε hε 0 1 duration (constructionHorizon ε hε duration)).path t‖ ≤
        constructionTolerance ε hε duration/2) :
    let P := (acquiredExperiment ε hε duration G hG).supportHistory ω
    (1/5:ℝ)<P.x t thought ∧ P.x t negativeThought<1/5 ∧
      (mind ε hε).reads.output (physicalReadState negativeThought (P.realPath t))<3/5 ∧
        0<P.W t thought token*P.x t token := by
  dsimp only
  let P := (acquiredExperiment ε hε duration G hG).supportHistory ω
  have hm := construction_read_margins ε hε duration t t.property
  have ht := (constructionTolerance_bounds ε hε duration).2.1
  have hq := abs_le.mp (acquired_coordinate_bound ε hε duration G hG ω t h
    (.inr (.inl thought)))
  have hn := abs_le.mp (acquired_coordinate_bound ε hε duration G hG ω t h
    (.inr (.inl negativeThought)))
  have hw := abs_le.mp (acquired_coordinate_bound ε hε duration G hG ω t h
    (.inl (thought,token)))
  have hx := abs_le.mp (acquired_coordinate_bound ε hε duration G hG ω t h
    (.inr (.inl token)))
  change -(constructionTolerance ε hε duration/2)≤P.x t thought-
    (omissionReference ε hε duration).x t thought ∧ P.x t thought-
      (omissionReference ε hε duration).x t thought≤constructionTolerance ε hε duration/2 at hq
  change -(constructionTolerance ε hε duration/2)≤P.x t negativeThought-
    (omissionReference ε hε duration).x t negativeThought ∧ P.x t negativeThought-
      (omissionReference ε hε duration).x t negativeThought≤
        constructionTolerance ε hε duration/2 at hn
  change -(constructionTolerance ε hε duration/2)≤P.W t thought token-
    (omissionReference ε hε duration).W t thought token ∧ P.W t thought token-
      (omissionReference ε hε duration).W t thought token≤
        constructionTolerance ε hε duration/2 at hw
  change -(constructionTolerance ε hε duration/2)≤P.x t token-
    (omissionReference ε hε duration).x t token ∧ P.x t token-
      (omissionReference ε hε duration).x t token≤constructionTolerance ε hε duration/2 at hx
  have hxN : P.x t negativeThought<11/100 := by linarith [hm.2.1]
  refine ⟨by linarith [hm.1],by linarith,?_,?_⟩
  · have hs := output_score_bound ε hε (P.realPath t) negativeThought
    change (mind ε hε).reads.output (physicalReadState negativeThought (P.realPath t))<
      P.x t negativeThought+2*ε at hs
    linarith
  · exact mul_pos (by linarith [hm.2.2.1]) (by linarith [hm.2.2.2])

theorem acquired_link_negative (ε : ℝ) (hε : 0 < ε) (duration : ℝ)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (ω : Ω)
    (h : ‖((acquiredExperiment ε hε duration G hG).supportHistory ω).state
      (constructionHorizon ε hε duration)-
      (reference ε hε 0 1 duration (constructionHorizon ε hε duration)).path
        ⟨constructionHorizon ε hε duration,(constructionHorizon ε hε duration).coe_nonneg,
          le_rfl⟩‖ ≤ constructionTolerance ε hε duration/2) :
    ((acquiredExperiment ε hε duration G hG).supportHistory ω).W
      (constructionHorizon ε hε duration) thought negativeWord<0 := by
  have hc := acquired_coordinate_bound ε hε duration G hG ω
    ⟨constructionHorizon ε hε duration,(constructionHorizon ε hε duration).coe_nonneg,
      le_rfl⟩ h (.inl (thought,negativeWord))
  have hm := (constructionTolerance_bounds ε hε duration).2.2
  have hn := construction_negative_link ε hε duration
  have hh := (abs_le.mp hc).2
  change ((acquiredExperiment ε hε duration G hG).supportHistory ω).W
    (constructionHorizon ε hε duration) thought negativeWord-
      (omissionReference ε hε duration).W (constructionHorizon ε hε duration)
        thought negativeWord≤constructionTolerance ε hε duration/2 at hh
  linarith

/-- The refractory interval excludes the negative port on every stream,
including streams outside the small-noise acquisition event. -/
theorem acquired_no_negative_act (ε : ℝ) (hε : 0 < ε) (duration : ℝ)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (ω : Ω) (k : ℕ) (s : ℝ) :
    let H := constructionHorizon ε hε duration
    let E := acquiredExperiment ε hε duration G hG
    (((E.supportHistory ω).native H false).search k).event ≠
      some (s,negativeThought) := by
  dsimp only
  intro he
  cases k with
  | zero =>
    have hi := quiet_initial_event ε hε _ (constructionNoise_positive ε hε duration)
      G hG (constructionHorizon ε hε duration) duration ω false
    change ((((acquiredExperiment ε hε duration G hG).supportHistory ω).native
      (constructionHorizon ε hε duration) false).search 0).event=some (0,checkPort) at hi
    rw [hi] at he
    have hc := congrArg (fun p : ℝ × Content ↦ p.2) (Option.some.inj he)
    norm_num [checkPort,negativeThought] at hc
  | succ k =>
    have hH : (constructionHorizon ε hε duration:ℝ)<1/5 := by
      linarith [constructionHorizon_small ε hε duration]
    have hn := short_native_none ε hε
      ((acquiredExperiment ε hε duration G hG).supportHistory ω) rfl rfl rfl
      (constructionHorizon ε hε duration) hH false k
    rw [hn] at he
    cases he

set_option maxHeartbeats 800000 in
-- Converting the nested own-run construction to its reference event expands
-- the complete coupled solver; the larger local budget permits that conversion.
/-- Inhibition, nonawareness and absence of a negative act are separate
conclusions on one measurable event. The interpretation of a negative
answer and a completed mentioned-card record are not inferred from them. -/
theorem finite_acquisition (ε : ℝ) (hε : 0 < ε) (hsmall : ε≤1/10)
    (duration : ℝ) (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    let H := constructionHorizon ε hε duration
    let E := acquiredExperiment ε hε duration G hG
    ∃ good : Set Ω,MeasurableSet good ∧ (99/100:ℝ)<G.μ.real good ∧
      ∀ ω ∈ good,
        (E.supportHistory ω).W H thought negativeWord<0 ∧
        (∀ t : HorizonTime (H:ℝ),
          (1/5:ℝ)<(E.supportHistory ω).x t thought ∧
          (E.supportHistory ω).x t negativeThought<1/5 ∧
          (mind ε hε).reads.output
            (physicalReadState negativeThought ((E.supportHistory ω).realPath t))<3/5 ∧
          0<(E.supportHistory ω).W t thought token*(E.supportHistory ω).x t token) ∧
        (∀ k s,(((E.supportHistory ω).native H false).search k).event ≠
          some (s,negativeThought)) := by
  dsimp only
  obtain ⟨good,hm,hp,hgood⟩ := construction_event ε hε duration G hG
  refine ⟨good,hm,hp,fun ω hω ↦ ⟨?_,?_,?_⟩⟩
  · exact acquired_link_negative ε hε duration G hG ω ((hgood ω hω).2
      ⟨constructionHorizon ε hε duration,(constructionHorizon ε hε duration).coe_nonneg,
        le_rfl⟩)
  · intro t
    exact acquired_read_margins ε hε hsmall duration G hG ω t ((hgood ω hω).2 t)
  · exact acquired_no_negative_act ε hε duration G hG ω

end
end MindFormal.Logic.L82.NG1
