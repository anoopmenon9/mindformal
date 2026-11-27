import MindFormal.Chapters.Ch10.L82.NGAcquisitionRead

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

/-! An acquired inhibitory link has an immediate negative contribution
only while its sender is active. This file proves that extra fact for the
constructed omission word, then identifies the complete instantaneous
raw-input comparison without freezing the rest of the physical history. -/
namespace MindFormal.Logic.L82.NG1
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

theorem reference_activity_lower (ε : ℝ) (hε : 0 < ε) (duration t : ℝ)
    (ht : 0≤t) (i : Content) :
    Real.exp (-t)*startActivity i≤(omissionReference ε hε duration).x t i := by
  let P := omissionReference ε hε duration
  have hc := P.activity_near_targetConv i (t1 := t) (ϖ := 0)
    (fun _ _ ↦ by change |(0:ℝ)|≤0; norm_num) t ⟨ht,le_rfl⟩
  have he : P.x t i=P.targetConv i t := by
    change |P.x t i-P.targetConv i t|≤2*0 at hc
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith))
  rw [he]
  unfold PhysicalGlobalData.targetConv expConv
  have hs : mindActivity (P.state 0) i=startActivity i := by
    rw [physicalGlobal_state_zero]
    rfl
  rw [hs]
  rw [show P.data.activity.ν=1 from rfl]
  simp only [neg_mul,one_mul]
  have hn : 0≤∫ s in (0:ℝ)..t,Real.exp s*P.target i s :=
    intervalIntegral.integral_nonneg ht fun s _ ↦
      mul_nonneg (Real.exp_pos _).le (P.target_bounds i s).1
  nlinarith [Real.exp_pos (-t)]

/-- The sender's own positive activity is retained in addition to its
positive trace. A traced but inactive cue would not have this conclusion. -/
theorem reference_word_active (ε : ℝ) (hε : 0 < ε) (duration : ℝ)
    (t : ℝ) (ht : t ∈ Icc 0 (constructionHorizon ε hε duration:ℝ)) :
    (9/40:ℝ)<(omissionReference ε hε duration).x t negativeWord := by
  have hl := reference_activity_lower ε hε duration t ht.1 negativeWord
  have hs : startActivity negativeWord=(1/4:ℝ) := by
    norm_num [startActivity,negativeWord,checkPort,thought,token]
  rw [hs] at hl
  have he := Real.add_one_le_exp (-t)
  have ht1 : t<1/10 := ht.2.trans_lt (constructionHorizon_small ε hε duration)
  linarith

variable {Ω : Type*} [MeasurableSpace Ω]

theorem acquired_word_active (ε : ℝ) (hε : 0 < ε) (duration : ℝ)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (ω : Ω) (t : HorizonTime (constructionHorizon ε hε duration:ℝ))
    (h : ‖((acquiredExperiment ε hε duration G hG).supportHistory ω).state t-
      (reference ε hε 0 1 duration (constructionHorizon ε hε duration)).path t‖ ≤
        constructionTolerance ε hε duration/2) :
    (1/5:ℝ)<((acquiredExperiment ε hε duration G hG).supportHistory ω).x t negativeWord := by
  have hc := (abs_le.mp (acquired_coordinate_bound ε hε duration G hG ω t h
    (.inr (.inl negativeWord)))).1
  change -(constructionTolerance ε hε duration/2)≤
    ((acquiredExperiment ε hε duration G hG).supportHistory ω).x t negativeWord-
      (omissionReference ε hε duration).x t negativeWord at hc
  have hr := reference_word_active ε hε duration t t.property
  have hb := (constructionTolerance_bounds ε hε duration).2.1
  linarith

/-- Remove just the tested word's current contribution, while retaining
every other relation, drive, value, residue and pool contributor. This is
a same-instant comparison, not an assertion about two evolved histories. -/
def rawWithoutWord (P : PhysicalGlobalData 6 2 Unit Unit) (t : ℝ) : ℝ :=
  P.data.drive (P.input t thought) (P.pulse t thought) (mindValue (P.state t) thought)+
    P.data.residue (mindTrace (P.state t) thought)+
      otherPrediction (P.state t) thought negativeWord

theorem complete_raw_split (P : PhysicalGlobalData 6 2 Unit Unit) (t : ℝ) :
    rawInput (fun i ↦ P.data.drive (P.input t i) (P.pulse t i) (mindValue (P.state t) i))
      (fun i ↦ P.data.residue (mindTrace (P.state t) i))
      (mindRelation (P.state t)) (mindActivity (P.state t)) thought=
        rawWithoutWord P t+P.W t thought negativeWord*P.x t negativeWord := by
  classical
  unfold rawInput rawWithoutWord otherPrediction PhysicalGlobalData.W PhysicalGlobalData.x
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ negativeWord)]
  ring

set_option maxHeartbeats 800000 in
-- The complete own-run expression occurs in both the event and the raw-input
-- identification; conversion expands the same nested solver construction.
/-- A positive-mass actual acquisition case includes a present inhibitory
sender and a positive lexical route. Its direct negative contribution is
proved separately from the candidate's semantic interpretation or response. -/
theorem acquired_direct_inhibition (ε : ℝ) (hε : 0 < ε) (hsmall : ε≤1/10)
    (duration : ℝ) (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    let E := acquiredExperiment ε hε duration G hG
    let H := constructionHorizon ε hε duration
    ∃ good : Set Ω,MeasurableSet good ∧ (99/100:ℝ)<G.μ.real good ∧
      ∀ ω ∈ good,
        let P := E.supportHistory ω
        P.W H thought negativeWord*P.x H negativeWord<0 ∧
        0<P.W H thought token*P.x H token ∧
        rawInput (fun i ↦ P.data.drive (P.input H i) (P.pulse H i)
          (mindValue (P.state H) i)) (fun i ↦ P.data.residue (mindTrace (P.state H) i))
          (mindRelation (P.state H)) (mindActivity (P.state H)) thought<rawWithoutWord P H := by
  dsimp only
  obtain ⟨good,hm,hp,hgood⟩ := construction_event ε hε duration G hG
  refine ⟨good,hm,hp,fun ω hω ↦ ?_⟩
  let t : HorizonTime (constructionHorizon ε hε duration:ℝ) :=
    ⟨constructionHorizon ε hε duration,(constructionHorizon ε hε duration).coe_nonneg,le_rfl⟩
  have he := (hgood ω hω).2 t
  have hw := acquired_link_negative ε hε duration G hG ω he
  have hx := acquired_word_active ε hε duration G hG ω t he
  have hl := (acquired_read_margins ε hε hsmall duration G hG ω t he).2.2.2
  have hn : ((acquiredExperiment ε hε duration G hG).supportHistory ω).W t thought
      negativeWord*((acquiredExperiment ε hε duration G hG).supportHistory ω).x t
        negativeWord<0 := mul_neg_of_neg_of_pos hw (by linarith)
  refine ⟨hn,hl,?_⟩
  rw [complete_raw_split]
  linarith

end
end MindFormal.Logic.L82.NG1
