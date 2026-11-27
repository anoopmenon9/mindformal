import MindFormal.Chapters.Ch16.A695LogicPaper.PaperPaymentWorld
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

/-- The scorer reads the literal committed paper, frozen strictly before
its declared deadline. Missing, malformed and late records remain arguments
of the same bounded score. Reward and cost use distinct reserved ports. -/
def receiptInput (initial : Tape Γ) (decode : Fin (viewCount Γ+4) → Command Γ)
    (draw : View Γ) (H K Λ : ℝ) (reward cost : Tape Γ → ℝ)
    (t : ℝ) (h : FiniteActionHistory (Fin (viewCount Γ+4))) : Fin (viewCount Γ+4) → ℝ :=
  if t≤K then observed initial decode (drawPattern draw) (paperBackground Γ) h
  else if t≤K+1 then postPayment (paperBackground Γ) Λ
    (reward (historyState initial decode (actionPast H h)))
    (cost (historyState initial decode (actionPast H h)))
  else fun _ ↦ paperBackground Γ

theorem receipt_input_measurable (initial : Tape Γ)
    (decode : Fin (viewCount Γ+4) → Command Γ) (draw : View Γ)
    (H K Λ : ℝ) (reward cost : Tape Γ → ℝ) :
    Measurable (fun p : ℝ × FiniteActionHistory (Fin (viewCount Γ+4)) ↦
      receiptInput initial decode draw H K Λ reward cost p.1 p.2) := by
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

theorem receipt_input_bounds (initial : Tape Γ)
    (decode : Fin (viewCount Γ+4) → Command Γ) (draw : View Γ)
    (H K Λ : ℝ) (hΛ : 0≤Λ) (reward cost : Tape Γ → ℝ) (R C : ℝ)
    (hR : 0≤R) (hC : 0≤C) (hr : ∀ s,0≤reward s ∧ reward s≤R)
    (hc : ∀ s,0≤cost s ∧ cost s≤C) (t : ℝ)
    (h : FiniteActionHistory (Fin (viewCount Γ+4))) (i : Fin (viewCount Γ+4)) :
    receiptInput initial decode draw H K Λ reward cost t h i∈Icc 0 (1+Λ*(R+C)) := by
  have hb:=paper_background_bounds (Γ:=Γ)
  have hbound : 1≤1+Λ*(R+C):=by
    have hn:=mul_nonneg hΛ (add_nonneg hR hC)
    linarith
  unfold receiptInput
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


variable {Y : Type*} [MeasurableSpace Y] [Countable Y] [MeasurableSingletonClass Y]

/-- Countable literal opponent records can be scored jointly with the
participant's own committed tape; no optimal reply is supplied. -/
theorem receipt_joint_measurable (initial : Tape Γ)
    (decode : Fin (viewCount Γ+4) → Command Γ) (draw : View Γ)
    (H K Λ : ℝ) (reward cost : Y → Tape Γ → ℝ) :
    Measurable (fun p : Y × (ℝ × FiniteActionHistory (Fin (viewCount Γ+4))) ↦
      receiptInput initial decode draw H K Λ (reward p.1) (cost p.1) p.2.1 p.2.2) :=
  measurable_from_prod_countable_right fun y ↦
    receipt_input_measurable initial decode draw H K Λ (reward y) (cost y)

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The actual opponent record is used only after its own native deadline.
All histories, failed submissions and the subsequent dynamics are retained. -/
def receiptWorld (P : EnvelopeParameters (viewCount Γ)) (σs : ℝ)
    (ground : EquationGround Ω (PageFamily.Coord (viewCount Γ+4)))
    (initial : Tape Γ) (decode : Fin (viewCount Γ+4) → Command Γ) (draw : View Γ)
    (H : ℝ) (K : ℝ≥0) (Λ : ℝ) (hΛ : 0 ≤ Λ) (record : Ω → Y)
    (adapted : @Measurable Ω Y (ground.filtration K) _ record)
    (reward cost : Y → Tape Γ → ℝ) (R C : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hr : ∀ y s,0 ≤ reward y s ∧ reward y s ≤ R)
    (hc : ∀ y s,0 ≤ cost y s ∧ cost y s ≤ C) : ConstructedWorld (drawMind P σs) ground where
  world:=fun t h ω ↦ receiptInput initial decode draw H K Λ (reward (record ω))
    (cost (record ω)) t h
  causal:={
    joint:=by
      have ht : Measurable (fun p : (ℝ≥0 ×
          {h : FiniteActionHistory (Fin (viewCount Γ+4)) // ChronologicalHistory h}) × Ω ↦
          (p.1.1 : ℝ)):=measurable_coe_nnreal_real.comp measurable_fst.fst
      have hh : Measurable (fun p : (ℝ≥0 ×
          {h : FiniteActionHistory (Fin (viewCount Γ+4)) // ChronologicalHistory h}) × Ω ↦
          p.1.2.val):=measurable_subtype_coe.comp measurable_fst.snd
      have hy : Measurable (fun p : (ℝ≥0 ×
          {h : FiniteActionHistory (Fin (viewCount Γ+4)) // ChronologicalHistory h}) × Ω ↦
          record p.2):=(adapted.mono (ground.filtration.le K) le_rfl).comp measurable_snd
      exact (receipt_joint_measurable initial decode draw H K Λ reward cost).comp
        (hy.prodMk (ht.prodMk (actionPast_measurable.comp (ht.prodMk hh))))
    history_progressive:=fun T ↦ by
      let filtration:=ground.filtration
      let : MeasurableSpace Ω:=filtration T
      have ht : Measurable (fun p : (Set.Iic T ×
          {h : FiniteActionHistory (Fin (viewCount Γ+4)) // ChronologicalHistory h}) × Ω ↦
          ((p.1.1 : ℝ≥0) : ℝ)):=measurable_coe_nnreal_real.comp
        (measurable_subtype_coe.comp measurable_fst.fst)
      have hh : Measurable (fun p : (Set.Iic T ×
          {h : FiniteActionHistory (Fin (viewCount Γ+4)) // ChronologicalHistory h}) × Ω ↦
          p.1.2.val):=measurable_subtype_coe.comp measurable_fst.snd
      by_cases hK : K ≤ T
      · have had : @Measurable Ω Y (filtration T) _ record:=
          adapted.mono (filtration.mono hK) le_rfl
        have hy : Measurable (fun p : (Set.Iic T ×
          {h : FiniteActionHistory (Fin (viewCount Γ+4)) // ChronologicalHistory h}) × Ω ↦
          record p.2):=had.comp measurable_snd
        exact (receipt_joint_measurable initial decode draw H K Λ reward cost).comp
          (hy.prodMk (ht.prodMk (actionPast_measurable.comp (ht.prodMk hh))))
      · have hm:=((observed_measurable initial decode (drawPattern draw)
          (paperBackground Γ)).comp
          (actionPast_measurable.comp (ht.prodMk hh)))
        convert hm using 1
        funext p
        have htime : ((p.1.1 : ℝ≥0) : ℝ) ≤ K:=by
          exact_mod_cast (p.1.1.property.trans (le_of_not_ge hK))
        exact ite_eq_left htime
    common_bound:=Filter.Eventually.of_forall fun ω h _ _ _ ↦
      ⟨1+Λ*(R+C),by positivity,fun t _ ↦
        (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 1+Λ*(R+C))).mpr fun i ↦ by
          have hb:=receipt_input_bounds initial decode draw H K Λ hΛ
            (reward (record ω)) (cost (record ω)) R C hR hC
            (hr (record ω)) (hc (record ω)) t (actionPast t h) i
          change ‖receiptInput initial decode draw H K Λ (reward (record ω))
            (cost (record ω)) t (actionPast t h) i‖ ≤ _
          rw [Real.norm_eq_abs,abs_of_nonneg hb.1]
          exact hb.2⟩}
  nonnegative:=fun ω h _ t _ i ↦ (receipt_input_bounds initial decode draw H K Λ hΛ
    (reward (record ω)) (cost (record ω)) R C hR hC
    (hr (record ω)) (hc (record ω)) t (actionPast t h) i).1
  off_sensed:=by
    intro _ _ _ _ _ i hi
    have he : (drawMind P σs).sensed=Finset.univ:=rfl
    exact False.elim (hi (he.symm ▸ Finset.mem_univ i))

end
end MindFormal.A695LogicPaper.PaperGames
