import MindFormal.Chapters.Ch16.A695LogicPaper.DrawNative
import MindFormal.Run.A695LogicPaper.DrawLocalComparison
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

/-- Conditional innovation pricing from the raw loading bounds of the
actual block. Other inputs, worlds and loading modes remain unrestricted. -/
theorem mode_failure_local (n : ℕ) (P : EnvelopeParameters n) {σs : ℝ}
    (hs : P.parameters.σ≤σs)
    (E : StateExperiment Ω (n+4) 2 Unit Unit (PageFamily.Coord (n+4))) (draw : Bool)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime E.ground.filtration
      (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (hH : ∀ᵐ ω ∂E.ground.μ,τ ω+1≤E.horizon)
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A)
    (hcap : ∀ ω∈A,∀ s : ℝ≥0,τ ω<s → s≤τ ω+1 → ∀ d,
      ∑ j,(E.ownLoading ω s (pricedRows n d) j)^2≤
        (modeCap n P.parameters.σ σs draw d)^2) :
    E.ground.μ.real (A ∩ E.ownExcursion (pricedRows n) (pricedBudget n P.K) τ 1)≤
      (if draw then drawPrice n P.K P.parameters.σ σs else
        ordinaryPrice n P.K P.parameters.σ)*E.ground.μ.real A := by
  let := E.ground.probability
  have hn := excursion_event E (pricedRows n) (pricedBudget n P.K)
    (modeCap n P.parameters.σ σs draw) (budget_pos n P.K_pos)
    (cap_pos n P.parameters.σ_pos (P.parameters.σ_pos.trans_le hs) draw)
    hτ 1 (by norm_num) hH hA hcap
  simp only [NNReal.coe_one,mul_one] at hn
  have hu : E.ground.μ.real
      (A ∩ E.ownExcursion (pricedRows n) (pricedBudget n P.K) τ 1)≤E.ground.μ.real A :=
    measureReal_mono inter_subset_left
  cases draw
  · rw [ordinary_price_sum] at hn
    simpa only [Bool.false_eq_true,ite_false,ordinaryPrice,
      min_mul_of_nonneg _ _ measureReal_nonneg,one_mul] using le_min hu hn
  · rw [draw_price_sum] at hn
    simpa only [ite_true,drawPrice,min_mul_of_nonneg _ _ measureReal_nonneg,one_mul] using
      le_min hu hn

/-- CRS.2 on the original continuing experiment, uniformly over every
entering state in the printed envelope. Failure pays for the written-bit
coupling and every next-entry coordinate in one conditional event. -/
theorem conditional_native_draw_local (n : ℕ) (P : EnvelopeParameters n) {σs : ℝ}
    (hs : P.parameters.σ ≤ σs)
    (E : StateExperiment Ω (n+4) 2 Unit Unit (PageFamily.Coord (n+4)))
    (hdata : ∀ ω,(E.supportHistory ω).data=P.parameters.mind.drift)
    (hreads : ∀ ω,(E.supportHistory ω).reads=P.parameters.mind.reads)
    (hpause : ∀ ω,(E.supportHistory ω).pause=P.parameters.mind.pause)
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
        sensoryCode n ({1,2} : Finset (Fin (n+4))))
    (hcap : ∀ ω∈A,∀ s : ℝ≥0,τ ω<s → s≤τ ω+1 → ∀ d,
      ∑ j,(E.ownLoading ω s (pricedRows n d) j)^2≤
        (modeCap n P.parameters.σ σs true d)^2)
    (hload₂ : ∀ ω∈A,∀ s∈Ioc (τ ω) (τ ω+1),∀ d,
      E.ownLoading ω s (.inr (.inl 2)) d=if d=activitySource 2 then σs else 0)
    (hload₁ : ∀ ω∈A,∀ s∈Ioc (τ ω) (τ ω+1),∀ d,
      E.ownLoading ω s (.inr (.inl 1)) d=if d=activitySource 1 then σs else 0) :
    E.ground.μ.real (A ∩ {ω |
      actualBit (E.supportHistory ω) ((τ ω : ℝ)+1) ≠
          decide (0<comparison n P σs E τ ω) ∨ ¬ drawExit n P E τ k ω}) ≤
      couplingPrice n P σs*E.ground.μ.real A := by
  let := E.ground.probability
  have hsp : 0<σs := P.parameters.σ_pos.trans_le hs
  have hν : 0<P.parameters.ν := by linarith [P.parameters.ν_lower]
  have hv : (bitScale P.parameters.ν σs^2).toNNReal≠0 :=
    ne_of_gt (Real.toNNReal_pos.mpr (sq_pos_of_pos (bit_scale_pos hν hsp)))
  have hcomp := native_comparison_local E 2 1 (activitySource 2) (activitySource 1)
    (draw_sources_distinct n) P.parameters.ν σs
    (fun ω ↦ by rw [hdata ω]; rfl) hτ hH hA
    (by
      intro ω hω s hs d
      convert hload₂ ω hω s hs d using 1
      split_ifs <;> rfl)
    (by
      intro ω hω s hs d
      convert hload₁ ω hω s hs d using 1
      split_ifs <;> rfl)
  let B := E.ownExcursion (pricedRows n) (pricedBudget n P.K) τ 1
  let valid := {ω | E.own.data.toPhysicalNoiseData.Good ω ∧ τ ω+1 ≤ E.horizon ∧
    activityFilter (E.supportHistory ω) (τ ω) 2 1-
      activityFilter (E.supportHistory ω) (τ ω) 1 1=comparison n P σs E τ ω}
  let good := A ∩ Bᶜ ∩ valid
  have hvalid : ∀ᵐ ω ∂E.ground.μ,ω ∈ A → ω ∈ valid := by
    filter_upwards [physicalBrownian_good_ae E.own.data.toPhysicalNoiseData,hH,
      hcomp] with ω hg hh hc hω
    exact ⟨hg,hh,hc hω hg⟩
  have hbad : E.ground.μ.real (A ∩ goodᶜ) ≤
      drawPrice n P.K P.parameters.σ σs*E.ground.μ.real A := by
    have he : (A ∩ goodᶜ)=ᵐ[E.ground.μ] A ∩ B := by
      filter_upwards [hvalid] with ω hv
      simp only [good,Set.mem_inter_iff,Set.mem_compl_iff]
      apply propext
      tauto
    rw [measureReal_congr he]
    exact mode_failure_local n P hs E true hτ hH hA hcap
  let error := fun ω ↦
    (E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath ((τ ω : ℝ)+1)) 2-
    (E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath ((τ ω : ℝ)+1)) 1-
    comparison n P σs E τ ω
  have herr (ω : Ω) (hω : ω ∈ good) : |error ω| ≤ biasBound n P := by
    have hb := score_contrast_error n P (E.supportHistory ω) (hdata ω) (hreads ω)
      (τ ω).coe_nonneg (hentry ω hω.1.1)
      (innovation_of_no_excursion n P E τ hω.2.1 hω.1.2)
      (hcode ω hω.1.1) (hinput ω hω.1.1)
    rw [hω.2.2.2] at hb
    exact hb
  have hexit (ω : Ω) (hω : ω ∈ good) : drawExit n P E τ k ω := by
    exact draw_block n P (E.supportHistory ω) (hdata ω) (hreads ω) (hpause ω)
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
