import MindFormal.Chapters.Ch16.A695LogicPaper.DrawNoise
import MindFormal.Chapters.Ch16.A695LogicPaper.DrawPrices
import MindFormal.Chapters.Ch16.A695LogicPaper.DrawContrast
import MindFormal.Chapters.Ch16.A695LogicPaper.DrawScores
import MindFormal.Tools.A695LogicPaper.DrawCoupling

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.PrivatePaper
noncomputable section
open Set MeasureTheory ProbabilityTheory A595Paper Logic.L82.Paper
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω]

def couplingPrice (n : ℕ) (P : EnvelopeParameters n) (σs : ℝ) : ℝ :=
  min 1 (drawPrice n P.K P.parameters.σ σs+
    2*biasBound n P/Real.sqrt (2*Real.pi*bitScale P.parameters.ν σs^2))

def drawExit (n : ℕ) (P : EnvelopeParameters n)
    (E : StateExperiment Ω (n+4) 2 Unit Unit (PageFamily.Coord (n+4)))
    (τ : Ω → ℝ≥0) (k : Ω → ℕ) (ω : Ω) : Prop :=
  Entry n P (E.supportHistory ω) ((τ ω : ℝ)+1) ∧
    ((((E.supportHistory ω).native E.horizon false).search (k ω+1)).event=
      some ((τ ω : ℝ)+1,drawPort (actualBit (E.supportHistory ω) ((τ ω : ℝ)+1)))) ∧
    (∀ i ∈ ({1,2} : Finset (Fin (n+4))),
      (1/5 : ℝ) ≤ (E.supportHistory ω).x ((τ ω : ℝ)+1) i) ∧
    (∀ i ∉ ({1,2} : Finset (Fin (n+4))),
      ¬ (1/5 : ℝ) ≤ (E.supportHistory ω).x ((τ ω : ℝ)+1) i)

theorem innovation_of_no_excursion (n : ℕ) (P : EnvelopeParameters n)
    (E : StateExperiment Ω (n+4) 2 Unit Unit (PageFamily.Coord (n+4)))
    (τ : Ω → ℝ≥0) {ω : Ω} (hg : E.own.data.toPhysicalNoiseData.Good ω)
    (hn : ω ∉ E.ownExcursion (pricedRows n) (pricedBudget n P.K) τ 1) :
    Innovation n P (E.supportHistory ω) (τ ω) := by
  constructor
  · intro i s hs
    have he := E.driver_of_no_excursion (pricedRows n) (pricedBudget n P.K) hg hn
      (r := (τ ω : ℝ)+s) ⟨by linarith [hs.1],by
        simp only [NNReal.coe_add,NNReal.coe_one]; linarith [hs.2]⟩
      (Sum.inl i)
    simpa only [Real.toNNReal_coe,pricedRows,pricedBudget] using he
  · intro s hs i j
    have he := E.driver_of_no_excursion (pricedRows n) (pricedBudget n P.K) hg hn
      (r := (τ ω : ℝ)+s) ⟨by linarith [hs.1],by
        simp only [NNReal.coe_add,NNReal.coe_one]; linarith [hs.2]⟩
      (Sum.inr (i,j))
    simpa only [Real.toNNReal_coe,pricedRows,pricedBudget] using he

/-- CRS.2 on the original continuing experiment, uniformly over every
entering state in the printed envelope. Failure pays for the written-bit
coupling and every next-entry coordinate in one conditional event. -/
theorem conditional_native_draw (n : ℕ) (P : EnvelopeParameters n) {σs : ℝ}
    (hs : P.parameters.σ ≤ σs)
    (E : StateExperiment Ω (n+4) 2 Unit Unit (PageFamily.Coord (n+4)))
    (hmind : E.mind=drawMind P σs)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime E.ground.filtration
      (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (hH : ∀ᵐ ω ∂E.ground.μ,τ ω+1 ≤ E.horizon)
    (k : Ω → ℕ) (previous : Ω → Fin (n+4))
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A)
    (hentry : ∀ ω ∈ A,Entry n P (E.supportHistory ω) (τ ω))
    (hevent : ∀ ω ∈ A,(((E.supportHistory ω).native E.horizon false).search (k ω)).event=
      some ((τ ω : ℝ),previous ω))
    (hcode : ∀ ω ∈ A,∀ t ∈ Icc (0 : ℝ) 1,∃ fg : Finset (Fin (n+4)),
      1 ≤ fg.card ∧ fg.card ≤ 2 ∧
        (E.supportHistory ω).input ((τ ω : ℝ)+t)=sensoryCode n fg)
    (hinput : ∀ ω ∈ A,∀ t ∈ Ioc (0 : ℝ) 1,
      (E.supportHistory ω).input ((τ ω : ℝ)+t)=
        sensoryCode n ({1,2} : Finset (Fin (n+4)))) :
    E.ground.μ.real (A ∩ {ω |
      actualBit (E.supportHistory ω) ((τ ω : ℝ)+1) ≠
          decide (0<comparison n P σs E τ ω) ∨ ¬ drawExit n P E τ k ω}) ≤
      couplingPrice n P σs*E.ground.μ.real A := by
  let := E.ground.probability
  have hsp : 0<σs := P.parameters.σ_pos.trans_le hs
  have hν : 0<P.parameters.ν := by linarith [P.parameters.ν_lower]
  have hv : (bitScale P.parameters.ν σs^2).toNNReal≠0 :=
    ne_of_gt (Real.toNNReal_pos.mpr (sq_pos_of_pos (bit_scale_pos hν hsp)))
  have h12 : (1 : Fin (n+4))≠2 := by
    intro h
    exact draw_sources_distinct n (congrArg activitySource h.symm)
  have hinputNN (ω : Ω) (hω : ω ∈ A) (s : ℝ≥0)
      (hs0 : s ∈ Ioc (τ ω) (τ ω+1)) :
      (E.supportHistory ω).input s=sensoryCode n ({1,2} : Finset (Fin (n+4))) := by
    have ht : (s : ℝ)-(τ ω : ℝ) ∈ Ioc (0 : ℝ) 1 := by
      exact ⟨sub_pos.mpr (by exact_mod_cast hs0.1),by
        have hh : (s : ℝ) ≤ (τ ω : ℝ)+1 := by exact_mod_cast hs0.2
        linarith⟩
    simpa only [add_sub_cancel] using hinput ω hω _ ht
  let B := E.ownExcursion (pricedRows n) (pricedBudget n P.K) τ 1
  let valid := {ω | E.own.data.toPhysicalNoiseData.Good ω ∧ τ ω+1 ≤ E.horizon ∧
    activityFilter (E.supportHistory ω) (τ ω) 2 1-
      activityFilter (E.supportHistory ω) (τ ω) 1 1=comparison n P σs E τ ω}
  let good := A ∩ Bᶜ ∩ valid
  have hvalid : ∀ᵐ ω ∂E.ground.μ,ω ∈ A → ω ∈ valid := by
    filter_upwards [physicalBrownian_good_ae E.own.data.toPhysicalNoiseData,hH,
      comparison_native n P hs E hmind hτ hH hA hinputNN] with ω hg hh hc hω
    exact ⟨hg,hh,hc hω hg⟩
  have hbad : E.ground.μ.real (A ∩ goodᶜ) ≤
      drawPrice n P.K P.parameters.σ σs*E.ground.μ.real A := by
    have he : (A ∩ goodᶜ)=ᵐ[E.ground.μ] A ∩ B := by
      filter_upwards [hvalid] with ω hv
      simp only [good,Set.mem_inter_iff,Set.mem_compl_iff]
      apply propext
      tauto
    rw [measureReal_congr he]
    apply mode_failure n P hs E hmind true hτ hH hA
    intro ω hω s hs0 hs1
    exact ⟨{1,2},by simp [h12],hinputNN ω hω s ⟨hs0,hs1⟩⟩
  have hd (ω : Ω) : (E.supportHistory ω).data=P.parameters.mind.drift := by
    change E.mind.drift=_
    rw [hmind]
    rfl
  have hr (ω : Ω) : (E.supportHistory ω).reads=P.parameters.mind.reads := by
    change E.mind.reads=_
    rw [hmind]
    rfl
  have hp (ω : Ω) : (E.supportHistory ω).pause=P.parameters.mind.pause := by
    change E.mind.pause=_
    rw [hmind]
    rfl
  let error := fun ω ↦
    (E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath ((τ ω : ℝ)+1)) 2-
    (E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath ((τ ω : ℝ)+1)) 1-
    comparison n P σs E τ ω
  have herr (ω : Ω) (hω : ω ∈ good) : |error ω| ≤ biasBound n P := by
    have hb := score_contrast_error n P (E.supportHistory ω) (hd ω) (hr ω)
      (τ ω).coe_nonneg (hentry ω hω.1.1)
      (innovation_of_no_excursion n P E τ hω.2.1 hω.1.2)
      (hcode ω hω.1.1) (hinput ω hω.1.1)
    rw [hω.2.2.2] at hb
    exact hb
  have hexit (ω : Ω) (hω : ω ∈ good) : drawExit n P E τ k ω := by
    exact draw_block n P (E.supportHistory ω) (hd ω) (hr ω) (hp ω)
      (τ ω).coe_nonneg (hentry ω hω.1.1)
      (innovation_of_no_excursion n P E τ hω.2.1 hω.1.2)
      (hcode ω hω.1.1) (hinput ω hω.1.1) E.horizon
      (by exact_mod_cast hω.2.2.1) (k ω) (previous ω) (hevent ω hω.1.1)
  have hn (ω : Ω) (_hω : ω ∈ good) :
      actualBit (E.supportHistory ω) ((τ ω : ℝ)+1)=
        decide (0<comparison n P σs E τ ω+error ω) := by
    unfold actualBit
    congr 1
    apply propext
    dsimp only [error]
    constructor <;> intro hh <;> linarith
  have hb : 0 ≤ biasBound n P := by
    have hk := P.K_pos
    have hχ := P.parameters.χ_pos
    unfold biasBound
    positivity
  have hl := comparison_law n P hsp E hτ
  have hc := conditional_joint_failure hl.1 hv hl.2 good error
    (fun ω ↦ actualBit (E.supportHistory ω) ((τ ω : ℝ)+1)) hb herr hn hA hbad
  have hsub : A ∩ {ω | actualBit (E.supportHistory ω) ((τ ω : ℝ)+1)≠
      decide (0<comparison n P σs E τ ω) ∨ ¬ drawExit n P E τ k ω} ⊆
      A ∩ {ω | actualBit (E.supportHistory ω) ((τ ω : ℝ)+1)≠
        decide (0<comparison n P σs E τ ω) ∨ ω ∉ good} := by
    rintro ω ⟨hω,hb | he⟩
    · exact ⟨hω,Or.inl hb⟩
    · exact ⟨hω,Or.inr (fun hg ↦ he (hexit ω hg))⟩
  apply (measureReal_mono hsub).trans
  simpa only [couplingPrice,Real.coe_toNNReal _ (sq_nonneg _)] using hc

end
end MindFormal.A695LogicPaper.PrivatePaper
