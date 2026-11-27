import MindFormal.Chapters.Ch16.A695LogicPaper.DrawGeneral
import MindFormal.Chapters.Ch16.A695LogicPaper.DrawNativeCertificate

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.PrivatePaper
noncomputable section
open Set MeasureTheory ProbabilityTheory A595Paper Logic.L82.Paper
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω]

theorem draw_certificate_price_local (n : ℕ) (P : EnvelopeParameters n) {σs : ℝ}
    (hs : P.parameters.σ ≤ σs)
    (E : StateExperiment Ω (n+4) 2 Unit Unit (PageFamily.Coord (n+4)))
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime E.ground.filtration
      (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (hH : ∀ᵐ ω ∂E.ground.μ,τ ω+1 ≤ E.horizon)
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A)
    (hcap : ∀ ω∈A,∀ s : ℝ≥0,τ ω<s → s≤τ ω+1 → ∀ d,
      ∑ j,(E.ownLoading ω s (pricedRows n d) j)^2≤
        (modeCap n P.parameters.σ σs true d)^2) :
    E.ground.μ.real (A ∩ (drawCertificate n P σs E τ)ᶜ) ≤
      couplingPrice n P σs*E.ground.μ.real A := by
  let := E.ground.probability
  have hsp := P.parameters.σ_pos.trans_le hs
  have hν : 0<P.parameters.ν := by linarith [P.parameters.ν_lower]
  have hv : (bitScale P.parameters.ν σs^2).toNNReal≠0 :=
    ne_of_gt (Real.toNNReal_pos.mpr (sq_pos_of_pos (bit_scale_pos hν hsp)))
  have hp := mode_failure_local n P hs E true hτ hH hA hcap
  have hl := comparison_law n P hsp E hτ
  have hc := conditional_certificate_price hl.1 hv hl.2
    (E.ownExcursion (pricedRows n) (pricedBudget n P.K) τ 1)
    (bias_nonneg n P) hA (by simpa only [ite_true] using hp)
  simpa only [drawCertificate,couplingPrice,Real.coe_toNNReal _ (sq_nonneg _)] using hc

/-- A joint certificate constructs the next actual native bit and complete
exit on this same physical run. Its probability and endpoint information are
proved above, so iteration does not assume a successful block. -/
theorem draw_certificate_native_local (n : ℕ) (P : EnvelopeParameters n) {σs : ℝ}
    (_hs : P.parameters.σ ≤ σs)
    (E : StateExperiment Ω (n+4) 2 Unit Unit (PageFamily.Coord (n+4)))
    (hdata : ∀ ω,(E.supportHistory ω).data=P.parameters.mind.drift)
    (hreads : ∀ ω,(E.supportHistory ω).reads=P.parameters.mind.reads)
    (hpause : ∀ ω,(E.supportHistory ω).pause=P.parameters.mind.pause)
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
      (E.supportHistory ω).input ((τ ω : ℝ)+t)=sensoryCode n ({1,2} : Finset (Fin (n+4))))
    (hload₂ : ∀ ω∈A,∀ s∈Ioc (τ ω) (τ ω+1),∀ d,
      E.ownLoading ω s (.inr (.inl 2)) d=if d=activitySource 2 then σs else 0)
    (hload₁ : ∀ ω∈A,∀ s∈Ioc (τ ω) (τ ω+1),∀ d,
      E.ownLoading ω s (.inr (.inl 1)) d=if d=activitySource 1 then σs else 0) :
    ∀ᵐ ω ∂E.ground.μ,ω ∈ A ∩ drawCertificate n P σs E τ →
      drawExit n P E τ k ω ∧ actualBit (E.supportHistory ω) ((τ ω : ℝ)+1)=
        decide (0<comparison n P σs E τ ω) := by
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
  filter_upwards [physicalBrownian_good_ae E.own.data.toPhysicalNoiseData,hH,
    hentry,hevent,hcode,hcomp]
    with ω hg hh he hv hc hz hω
  have hcert := hω.2
  have hn := innovation_of_no_excursion n P E τ hg hcert.1
  refine ⟨draw_block n P (E.supportHistory ω) (hdata ω) (hreads ω) (hpause ω) (τ ω).coe_nonneg
    (he hω.1) hn (hc hω.1) (hinput ω hω.1) E.horizon (by exact_mod_cast hh)
      (k ω) (previous ω) (hv hω.1),?_⟩
  have herr := score_contrast_error n P (E.supportHistory ω) (hdata ω) (hreads ω) (τ ω).coe_nonneg
    (he hω.1) hn (hc hω.1) (hinput ω hω.1)
  have hz' : activityFilter (E.supportHistory ω) (τ ω) 2 1-
      activityFilter (E.supportHistory ω) (τ ω) 1 1=comparison n P σs E τ ω := hz hω.1 hg
  rw [hz'] at herr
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
