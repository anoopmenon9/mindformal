import MindFormal.Example.RedundantPrice.Execution
import MindFormal.Tools.ContractCompletion.Probability

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.RedundantPrice
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω]

theorem failure_small {ε : ℝ} (hε : 0 < ε) (hsmall : ε ≤ 1/10000000) :
    failure ε < (1/4:ℝ) := by
  have hs : ε^2 ≤ (1/10000000:ℝ)^2 :=
    (sq_le_sq₀ hε.le (by norm_num)).mpr hsmall
  have ht : (12:ℝ) ≤ 1/(6*ε^2) := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith
  have he12 : (1664:ℝ) < Real.exp 12 := by
    have he : (2:ℝ)<Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hp : (2:ℝ)^12 < (Real.exp 1)^12 := by gcongr
    have hid : Real.exp (12:ℝ)=Real.exp 1^12 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hid]
    norm_num at hp
    linarith
  have he := he12.trans_le (Real.exp_le_exp.mpr ht)
  unfold failure
  rw [Real.exp_neg,← div_eq_mul_inv]
  apply (div_lt_iff₀ (Real.exp_pos _)).mpr
  linarith

theorem cue_measurable (ε : ℝ) (hε : 0 < ε) (expanded : Bool)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    Measurable (fun ω ↦ mindActivity
      (((experiment ε hε expanded G hG).supportHistory ω).state horizon) 2) := by
  let E := experiment ε hε expanded G hG
  have hm := (physicalBrownian_adapted_stopping E.own.data.toPhysicalNoiseData).1 duration
  have hm' := hm.mono (G.filtration.le duration) le_rfl
  have hh := (measurable_pi_apply (.inr (.inl (2:Fin 13)))).comp
    (measurable_subtype_coe.comp hm')
  change Measurable (fun ω ↦ ((E.supportHistory ω).path horizon.toNNReal).val
    (.inr (.inl (2:Fin 13))))
  have hd : horizon.toNNReal=duration := by
    ext; exact Real.coe_toNNReal _ horizon_pos.le
  rw [hd]
  exact hh

def joint (ε : ℝ) (hε : 0 < ε) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) : Set Ω :=
  {ω | (experiment ε hε false G hG).supportRecord 3 false 1 ω=(horizon,Sum.inl 1) ∧
    ω ∈ purchase ε hε true G hG ∧
    (23/100:ℝ) < mindActivity (((experiment ε hε false G hG).supportHistory ω).state horizon) 2 ∧
    mindActivity (((experiment ε hε true G hG).supportHistory ω).state horizon) 2 < 23/100 ∧
    (executed ε hε false G hG ω).buyerUnits=0 ∧
    (executed ε hε true G hG ω).buyerUnits=1}

theorem joint_measurable (ε : ℝ) (hε : 0 < ε) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) : MeasurableSet (joint ε hε G hG) := by
  have hr := (experiment ε hε false G hG).support_record_measurable 3 false 1
    (measurableSet_singleton (horizon,Sum.inl (1:Fin 13)))
  have hp := purchase_measurable ε hε true G hG
  have ha := measurableSet_lt (measurable_const (a := (23/100:ℝ)))
    (cue_measurable ε hε false G hG)
  have hu := measurableSet_lt (cue_measurable ε hε true G hG)
    (measurable_const (a := (23/100:ℝ)))
  have heq : joint ε hε G hG =
      {ω | (experiment ε hε false G hG).supportRecord 3 false 1 ω=(horizon,Sum.inl 1)} ∩
      purchase ε hε true G hG ∩
      {ω | (23/100:ℝ) < mindActivity
        (((experiment ε hε false G hG).supportHistory ω).state horizon) 2} ∩
      {ω | mindActivity (((experiment ε hε true G hG).supportHistory ω).state horizon) 2 <
        (23/100:ℝ)} := by
    ext ω
    simp only [joint,mem_ofPred_eq,mem_inter_iff]
    constructor
    · rintro ⟨hr,hp,ha,hu,_,_⟩; exact ⟨⟨⟨hr,hp⟩,ha⟩,hu⟩
    · rintro ⟨⟨⟨hr,hp⟩,ha⟩,hu⟩
      have hn : ω ∉ purchase ε hε false G hG := by
        intro hn
        change (experiment ε hε false G hG).supportRecord 3 false 1 ω=_ at hn
        rw [hr] at hn
        norm_num at hn
      exact ⟨hr,hp,ha,hu,by simp [executed,hn,settle],(executed_iff ε hε true G hG ω).mpr hp⟩
  rw [heq]
  exact ((hr.inter hp).inter ha).inter hu

/-- Joint law, both marginal purchase probabilities and their strictly positive separation.
The one thirteen-content event is charged once and no independence is assumed. -/
theorem joint_law (ε : ℝ) (hε : 0 < ε) (hsmall : ε ≤ 1/10000000)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    MeasurableSet (joint ε hε G hG) ∧
    1-failure ε ≤ G.μ.real (joint ε hε G hG) ∧
    G.μ.real (purchase ε hε false G hG) ≤ failure ε ∧
    1-failure ε ≤ G.μ.real (purchase ε hε true G hG) ∧
    0 < 1-2*failure ε ∧
    1-2*failure ε ≤ G.μ.real (purchase ε hε true G hG)-
      G.μ.real (purchase ε hε false G hG) := by
  let := G.probability
  obtain ⟨good,hm,hp,hgood⟩ := native_family ε hε hsmall G hG
  have hj : good ⊆ joint ε hε G hG := by
    intro ω hω
    have hf := hgood ω hω false
    have ht := hgood ω hω true
    have hr : (experiment ε hε false G hG).supportRecord 3 false 1 ω=(horizon,Sum.inl 1) :=
      hf.2.2.2.1
    have hpt : ω ∈ purchase ε hε true G hG := ht.2.2.2.1
    have hnf : ω ∉ purchase ε hε false G hG := by
      intro hn
      change (experiment ε hε false G hG).supportRecord 3 false 1 ω=_ at hn
      rw [hr] at hn
      norm_num at hn
    exact ⟨hr,hpt,hf.2.2.2.2.1,ht.2.2.2.2.1,
      by simp [executed,hnf,settle],(executed_iff ε hε true G hG ω).mpr hpt⟩
  have hpm : 1-failure ε ≤ G.μ.real (purchase ε hε true G hG) :=
    hp.trans (measureReal_mono fun ω hω ↦ (hj hω).2.1)
  have hfm : G.μ.real (purchase ε hε false G hG) ≤ failure ε := by
    have hsub : purchase ε hε false G hG ⊆ goodᶜ := by
      intro ω hω hgoodω
      have hh := (hj hgoodω).1
      change (experiment ε hε false G hG).supportRecord 3 false 1 ω=_ at hω
      rw [hh] at hω
      norm_num at hω
    have hc := probReal_add_probReal_compl (μ := G.μ) hm
    have hh := measureReal_mono (μ := G.μ) hsub
    linarith
  have hs := failure_small hε hsmall
  exact ⟨joint_measurable ε hε G hG,hp.trans (measureReal_mono hj),hfm,hpm,
    by linarith,by linarith⟩

end
end MindFormal.RedundantPrice
