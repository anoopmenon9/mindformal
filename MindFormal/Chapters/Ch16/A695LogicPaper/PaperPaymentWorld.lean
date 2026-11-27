import MindFormal.Chapters.Ch16.A695LogicPaper.PaperGameDelivery
import MindFormal.Run.A695LogicPaper.PaperMeasurable

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.PaperGames
noncomputable section
open Set MeasureTheory A595Paper PrivatePaper
open scoped NNReal
attribute [local instance] Classical.propDecidable Classical.decEq

variable {Γ : Type*} [Fintype Γ]

def postPayment (b Λ reward cost : ℝ) : Fin (viewCount Γ+4) → ℝ :=
  fun i ↦ b+(if i=0 then Λ*reward else 0)+(if i=3 then Λ*cost else 0)

/-- The scorer reads the literal committed paper, frozen strictly before
its declared deadline. Missing, malformed and late records remain arguments
of the same bounded score. Reward and cost use distinct reserved ports. -/
def paymentInput (initial : Tape Γ) (decode : Fin (viewCount Γ+4) → Command Γ)
    (draw : View Γ) (H Λ : ℝ) (reward cost : Tape Γ → ℝ)
    (t : ℝ) (h : FiniteActionHistory (Fin (viewCount Γ+4))) : Fin (viewCount Γ+4) → ℝ :=
  if t≤H then observed initial decode (drawPattern draw) (paperBackground Γ) h
  else if t≤H+1 then postPayment (paperBackground Γ) Λ
    (reward (historyState initial decode (actionPast H h)))
    (cost (historyState initial decode (actionPast H h)))
  else fun _ ↦ paperBackground Γ

theorem payment_input_measurable (initial : Tape Γ)
    (decode : Fin (viewCount Γ+4) → Command Γ) (draw : View Γ)
    (H Λ : ℝ) (reward cost : Tape Γ → ℝ) :
    Measurable (fun p : ℝ × FiniteActionHistory (Fin (viewCount Γ+4)) ↦
      paymentInput initial decode draw H Λ reward cost p.1 p.2) := by
  have hp : Measurable (fun p : ℝ × FiniteActionHistory (Fin (viewCount Γ+4)) ↦
      actionPast H p.2) := actionPast_measurable.comp (measurable_const.prodMk measurable_snd)
  have hr:=(history_read_measurable initial decode reward).comp hp
  have hc:=(history_read_measurable initial decode cost).comp hp
  have hpost : Measurable (fun p : ℝ × FiniteActionHistory (Fin (viewCount Γ+4)) ↦
      postPayment (Γ:=Γ) (paperBackground Γ) Λ
        (reward (historyState initial decode (actionPast H p.2)))
        (cost (historyState initial decode (actionPast H p.2)))) := by
    apply measurable_pi_iff.mpr
    intro i
    dsimp only [postPayment]
    split_ifs
    · exact (measurable_const.add (hr.const_mul Λ)).add (hc.const_mul Λ)
    · exact (measurable_const.add (hr.const_mul Λ)).add measurable_const
    · exact (measurable_const.add measurable_const).add (hc.const_mul Λ)
    · exact measurable_const
  exact ((observed_measurable initial decode (drawPattern draw) (paperBackground Γ)).comp
    measurable_snd).ite (measurableSet_le measurable_fst measurable_const)
      (hpost.ite (measurableSet_le measurable_fst measurable_const) measurable_const)

theorem payment_input_bounds (initial : Tape Γ)
    (decode : Fin (viewCount Γ+4) → Command Γ) (draw : View Γ)
    (H Λ : ℝ) (hΛ : 0≤Λ) (reward cost : Tape Γ → ℝ) (R C : ℝ)
    (hR : 0≤R) (hC : 0≤C) (hr : ∀ s,0≤reward s ∧ reward s≤R)
    (hc : ∀ s,0≤cost s ∧ cost s≤C) (t : ℝ)
    (h : FiniteActionHistory (Fin (viewCount Γ+4))) (i : Fin (viewCount Γ+4)) :
    paymentInput initial decode draw H Λ reward cost t h i∈Icc 0 (1+Λ*(R+C)) := by
  have hb:=paper_background_bounds (Γ:=Γ)
  have hbound : 1≤1+Λ*(R+C):=by
    have hn:=mul_nonneg hΛ (add_nonneg hR hC)
    linarith
  unfold paymentInput
  split_ifs
  · exact ⟨(observation_bounds (drawPattern draw) hb _ i).1,
      (observation_bounds (drawPattern draw) hb _ i).2.trans hbound⟩
  · dsimp only [postPayment]
    have hrr:=hr (historyState initial decode (actionPast H h))
    have hcc:=hc (historyState initial decode (actionPast H h))
    have hrb:=mul_le_mul_of_nonneg_left hrr.2 hΛ
    have hcb:=mul_le_mul_of_nonneg_left hcc.2 hΛ
    have hrp:=mul_nonneg hΛ hrr.1
    have hcp:=mul_nonneg hΛ hcc.1
    split_ifs <;> constructor <;> nlinarith [hb.1,hb.2]
  · exact ⟨hb.1,hb.2.trans hbound⟩

/-- This full causal world delivers the scored reward and cost after
commitment. Its complete original neural dynamics continue on all branches.
The world performs ordinary scoring, not the participant's choice. -/
def paymentWorld {Ω : Type*} [MeasurableSpace Ω]
    (P : EnvelopeParameters (viewCount Γ)) (σs : ℝ)
    (ground : EquationGround Ω (PageFamily.Coord (viewCount Γ+4)))
    (initial : Tape Γ) (decode : Fin (viewCount Γ+4) → Command Γ) (draw : View Γ)
    (H Λ : ℝ) (hΛ : 0≤Λ) (reward cost : Tape Γ → ℝ) (R C : ℝ)
    (hR : 0≤R) (hC : 0≤C) (hr : ∀ s,0≤reward s ∧ reward s≤R)
    (hc : ∀ s,0≤cost s ∧ cost s≤C) : ConstructedWorld (drawMind P σs) ground where
  world:=fun t h _ ↦ paymentInput initial decode draw H Λ reward cost t h
  causal:={
    joint:=by
      have ht : Measurable (fun p : (ℝ≥0 ×
          {h : FiniteActionHistory (Fin (viewCount Γ+4)) // ChronologicalHistory h}) × Ω ↦
          (p.1.1 : ℝ)):=measurable_coe_nnreal_real.comp measurable_fst.fst
      have hh : Measurable (fun p : (ℝ≥0 ×
          {h : FiniteActionHistory (Fin (viewCount Γ+4)) // ChronologicalHistory h}) × Ω ↦
          p.1.2.val):=measurable_subtype_coe.comp measurable_fst.snd
      exact (payment_input_measurable initial decode draw H Λ reward cost).comp
        (ht.prodMk (actionPast_measurable.comp (ht.prodMk hh)))
    history_progressive:=fun T ↦ by
      let : MeasurableSpace Ω:=ground.filtration T
      have ht : Measurable (fun p : (Set.Iic T ×
          {h : FiniteActionHistory (Fin (viewCount Γ+4)) // ChronologicalHistory h}) × Ω ↦
          ((p.1.1 : ℝ≥0) : ℝ)):=measurable_coe_nnreal_real.comp
        (measurable_subtype_coe.comp measurable_fst.fst)
      have hh : Measurable (fun p : (Set.Iic T ×
          {h : FiniteActionHistory (Fin (viewCount Γ+4)) // ChronologicalHistory h}) × Ω ↦
          p.1.2.val):=measurable_subtype_coe.comp measurable_fst.snd
      exact (payment_input_measurable initial decode draw H Λ reward cost).comp
        (ht.prodMk (actionPast_measurable.comp (ht.prodMk hh)))
    common_bound:=Filter.Eventually.of_forall fun _ h _ _ _ ↦
      ⟨1+Λ*(R+C),by positivity,fun t _ ↦
        (pi_norm_le_iff_of_nonneg (by positivity : 0≤1+Λ*(R+C))).mpr fun i ↦ by
          have hb:=payment_input_bounds initial decode draw H Λ hΛ reward cost R C
            hR hC hr hc t (actionPast t h) i
          change ‖paymentInput initial decode draw H Λ reward cost t (actionPast t h) i‖≤_
          rw [Real.norm_eq_abs,abs_of_nonneg hb.1]
          exact hb.2⟩}
  nonnegative:=fun _ h _ t _ i ↦ (payment_input_bounds initial decode draw H Λ hΛ
    reward cost R C hR hC hr hc t (actionPast t h) i).1
  off_sensed:=by
    intro _ _ _ _ _ i hi
    have he : (drawMind P σs).sensed=Finset.univ:=rfl
    exact False.elim (hi (he.symm ▸ Finset.mem_univ i))

end
end MindFormal.A695LogicPaper.PaperGames
