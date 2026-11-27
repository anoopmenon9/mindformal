import MindFormal.Chapters.Ch16.A695LogicPaper.DrawNative
import MindFormal.Run.A695LogicPaper.DrawSourcesKnown
import MindFormal.Tools.A695LogicPaper.DrawCertificate

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.PrivatePaper
noncomputable section
open Set MeasureTheory ProbabilityTheory A595Paper Logic.L82.Paper
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

def drawCertificate (n : ℕ) (P : EnvelopeParameters n) (σs : ℝ)
    (E : StateExperiment Ω (n+4) 2 Unit Unit (PageFamily.Coord (n+4)))
    (τ : Ω → ℝ≥0) : Set Ω :=
  (E.ownExcursion (pricedRows n) (pricedBudget n P.K) τ 1)ᶜ ∩
    {ω | biasBound n P < |comparison n P σs E τ ω|}

theorem bias_nonneg (n : ℕ) (P : EnvelopeParameters n) : 0 ≤ biasBound n P := by
  have hk := P.K_pos
  have hχ := P.parameters.χ_pos
  unfold biasBound
  positivity

theorem draw_certificate_known (n : ℕ) (P : EnvelopeParameters n) (σs : ℝ)
    (E : StateExperiment Ω (n+4) 2 Unit Unit (PageFamily.Coord (n+4))) (a : ℝ≥0) :
    MeasurableSet[E.ground.filtration (a+1)]
      (drawCertificate n P σs E (fun _ ↦ a)) := by
  have hb := own_excursion_at_known E (pricedRows n) (pricedBudget n P.K) a 1
  have hz := freshContrast_at_known E a
    (contrastRow (activitySource (2 : Fin (n+4))) (activitySource 1))
      P.parameters.ν (Real.sqrt 2*σs) 1
  have hm : MeasurableSet[E.ground.filtration (a+1)]
      {ω | biasBound n P < |comparison n P σs E (fun _ ↦ a) ω|} := by
    let : MeasurableSpace Ω := E.ground.filtration (a+1)
    exact measurableSet_lt measurable_const hz.abs
  exact hb.compl.inter hm

theorem draw_certificate_price (n : ℕ) (P : EnvelopeParameters n) {σs : ℝ}
    (hs : P.parameters.σ ≤ σs)
    (E : StateExperiment Ω (n+4) 2 Unit Unit (PageFamily.Coord (n+4)))
    (hmind : E.mind=drawMind P σs)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime E.ground.filtration
      (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (hH : ∀ᵐ ω ∂E.ground.μ,τ ω+1 ≤ E.horizon)
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A)
    (hinput : ∀ ω ∈ A,∀ s : ℝ≥0,τ ω<s → s ≤ τ ω+1 →
      (E.supportHistory ω).input s=sensoryCode n ({1,2} : Finset (Fin (n+4)))) :
    E.ground.μ.real (A ∩ (drawCertificate n P σs E τ)ᶜ) ≤
      couplingPrice n P σs*E.ground.μ.real A := by
  let := E.ground.probability
  have hsp := P.parameters.σ_pos.trans_le hs
  have hν : 0<P.parameters.ν := by linarith [P.parameters.ν_lower]
  have hv : (bitScale P.parameters.ν σs^2).toNNReal≠0 :=
    ne_of_gt (Real.toNNReal_pos.mpr (sq_pos_of_pos (bit_scale_pos hν hsp)))
  have h12 : (1 : Fin (n+4))≠2 := by
    intro h
    exact draw_sources_distinct n (congrArg activitySource h.symm)
  have hp := mode_failure n P hs E hmind true hτ hH hA
    (fun ω hω s hs0 hs1 ↦ ⟨{1,2},by simp [h12],hinput ω hω s hs0 hs1⟩)
  have hl := comparison_law n P hsp E hτ
  have hc := conditional_certificate_price hl.1 hv hl.2
    (E.ownExcursion (pricedRows n) (pricedBudget n P.K) τ 1)
    (bias_nonneg n P) hA (by simpa only [ite_true] using hp)
  simpa only [drawCertificate,couplingPrice,Real.coe_toNNReal _ (sq_nonneg _)] using hc

/-- A joint certificate constructs the next actual native bit and complete
exit on this same physical run. Its probability and endpoint information are
proved above, so iteration does not assume a successful block. -/
theorem draw_certificate_native (n : ℕ) (P : EnvelopeParameters n) {σs : ℝ}
    (hs : P.parameters.σ ≤ σs)
    (E : StateExperiment Ω (n+4) 2 Unit Unit (PageFamily.Coord (n+4)))
    (hmind : E.mind=drawMind P σs)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime E.ground.filtration
      (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (hH : ∀ᵐ ω ∂E.ground.μ,τ ω+1 ≤ E.horizon)
    (k : Ω → ℕ) (previous : Ω → Fin (n+4))
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A)
    (hentry : ∀ᵐ ω ∂E.ground.μ,ω ∈ A → Entry n P (E.supportHistory ω) (τ ω))
    (hevent : ∀ᵐ ω ∂E.ground.μ,ω ∈ A →
      (((E.supportHistory ω).native E.horizon false).search (k ω)).event=
        some ((τ ω : ℝ),previous ω))
    (hcode : ∀ᵐ ω ∂E.ground.μ,ω ∈ A → ∀ t ∈ Icc (0 : ℝ) 1,
      ∃ fg : Finset (Fin (n+4)),1 ≤ fg.card ∧ fg.card ≤ 2 ∧
        (E.supportHistory ω).input ((τ ω : ℝ)+t)=sensoryCode n fg)
    (hinput : ∀ ω ∈ A,∀ t ∈ Ioc (0 : ℝ) 1,
      (E.supportHistory ω).input ((τ ω : ℝ)+t)=sensoryCode n ({1,2} : Finset (Fin (n+4)))) :
    ∀ᵐ ω ∂E.ground.μ,ω ∈ A ∩ drawCertificate n P σs E τ →
      drawExit n P E τ k ω ∧ actualBit (E.supportHistory ω) ((τ ω : ℝ)+1)=
        decide (0<comparison n P σs E τ ω) := by
  have hinputNN (ω : Ω) (hω : ω ∈ A) (s : ℝ≥0)
      (hst : s ∈ Ioc (τ ω) (τ ω+1)) :
      (E.supportHistory ω).input s=sensoryCode n ({1,2} : Finset (Fin (n+4))) := by
    have ht : (s : ℝ)-(τ ω : ℝ) ∈ Ioc (0 : ℝ) 1 := by
      refine ⟨sub_pos.mpr (by exact_mod_cast hst.1),?_⟩
      have hh : (s : ℝ) ≤ (τ ω : ℝ)+1 := by exact_mod_cast hst.2
      linarith
    simpa only [add_sub_cancel] using hinput ω hω _ ht
  filter_upwards [physicalBrownian_good_ae E.own.data.toPhysicalNoiseData,hH,
    hentry,hevent,hcode,comparison_native n P hs E hmind hτ hH hA hinputNN]
    with ω hg hh he hv hc hz hω
  have hcert := hω.2
  have hd : (E.supportHistory ω).data=P.parameters.mind.drift := by
    change E.mind.drift=_
    rw [hmind]
    rfl
  have hr : (E.supportHistory ω).reads=P.parameters.mind.reads := by
    change E.mind.reads=_
    rw [hmind]
    rfl
  have hp : (E.supportHistory ω).pause=P.parameters.mind.pause := by
    change E.mind.pause=_
    rw [hmind]
    rfl
  have hn := innovation_of_no_excursion n P E τ hg hcert.1
  refine ⟨draw_block n P (E.supportHistory ω) hd hr hp (τ ω).coe_nonneg
    (he hω.1) hn (hc hω.1) (hinput ω hω.1) E.horizon (by exact_mod_cast hh)
      (k ω) (previous ω) (hv hω.1),?_⟩
  have herr := score_contrast_error n P (E.supportHistory ω) hd hr (τ ω).coe_nonneg
    (he hω.1) hn (hc hω.1) (hinput ω hω.1)
  rw [hz hω.1 hg] at herr
  have hs0 := sign_stable (bias_nonneg n P) herr hcert.2
  unfold actualBit
  congr 1
  apply propext
  constructor
  · intro ht
    apply hs0.mp
    linarith
  · intro ht
    have hh := hs0.mpr ht
    linarith

end
end MindFormal.A695LogicPaper.PrivatePaper
