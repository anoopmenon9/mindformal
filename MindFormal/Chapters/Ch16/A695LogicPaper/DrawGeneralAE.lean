import MindFormal.Chapters.Ch16.A695LogicPaper.DrawGeneralCertificate
import MindFormal.Chapters.Ch16.A695LogicPaper.DrawOrdinaryNative

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.PrivatePaper
noncomputable section
open Set MeasureTheory ProbabilityTheory A595Paper Logic.L82.Paper
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Original-row bounds and literal primitive block coefficients suffice on
any native experiment. The hypotheses describe entering state, current input
and local coefficients; the next bit, full exit and price are conclusions. -/
theorem draw_certificate_general_ae (n : ℕ) (P : EnvelopeParameters n) {σs : ℝ}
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
    (hentry : ∀ᵐ ω ∂E.ground.μ,ω ∈ A → Entry n P (E.supportHistory ω) (τ ω))
    (hevent : ∀ᵐ ω ∂E.ground.μ,ω ∈ A →
      (((E.supportHistory ω).native E.horizon false).search (k ω)).event=
        some ((τ ω : ℝ),previous ω))
    (hcode : ∀ᵐ ω ∂E.ground.μ,ω ∈ A → ∀ t ∈ Icc (0 : ℝ) 1,
      ∃ fg : Finset (Fin (n+4)),1 ≤ fg.card ∧ fg.card ≤ 2 ∧
        (E.supportHistory ω).input ((τ ω : ℝ)+t)=sensoryCode n fg)
    (hinput : ∀ᵐ ω ∂E.ground.μ,ω ∈ A → ∀ t ∈ Ioc (0 : ℝ) 1,
      (E.supportHistory ω).input ((τ ω : ℝ)+t)=sensoryCode n ({1,2} : Finset (Fin (n+4))))
    (hcap : ∀ᵐ ω ∂E.ground.μ,ω∈A → ∀ s : ℝ≥0,τ ω<s → s≤τ ω+1 → ∀ d,
      ∑ j,(E.ownLoading ω s (pricedRows n d) j)^2≤
        (modeCap n P.parameters.σ σs true d)^2)
    (hload₂ : ∀ᵐ ω ∂E.ground.μ,ω∈A → ∀ s∈Ioc (τ ω) (τ ω+1),∀ d,
      E.ownLoading ω s (.inr (.inl 2)) d=if d=activitySource 2 then σs else 0)
    (hload₁ : ∀ᵐ ω ∂E.ground.μ,ω∈A → ∀ s∈Ioc (τ ω) (τ ω+1),∀ d,
      E.ownLoading ω s (.inr (.inl 1)) d=if d=activitySource 1 then σs else 0) :
    E.ground.μ.real (A ∩ (drawCertificate n P σs E τ)ᶜ) ≤
        couplingPrice n P σs*E.ground.μ.real A ∧
      ∀ᵐ ω ∂E.ground.μ,ω ∈ A ∩ drawCertificate n P σs E τ →
        drawExit n P E τ k ω ∧ actualBit (E.supportHistory ω) ((τ ω : ℝ)+1)=
          decide (0<comparison n P σs E τ ω) := by
  have hQ := hinput.and (hcap.and (hload₂.and hload₁))
  obtain ⟨C,hC,hCa,hCi⟩ := full_measure_at_cut E hτ hQ
  have hc := draw_certificate_price_local n P hs E hτ hH (hA.inter hC)
    (fun ω hω ↦ (hCi ω hω.2).2.1 hω.1)
  have hn := draw_certificate_native_local n P hs E hdata hreads hpause hτ hH
    k previous (hA.inter hC)
    (hentry.mono fun _ h hω ↦ h hω.1)
    (hevent.mono fun _ h hω ↦ h hω.1)
    (hcode.mono fun _ h hω ↦ h hω.1)
    (fun ω hω ↦ (hCi ω hω.2).1 hω.1)
    (fun ω hω ↦ (hCi ω hω.2).2.2.1 hω.1)
    (fun ω hω ↦ (hCi ω hω.2).2.2.2 hω.1)
  have he : A ∩ C=ᵐ[E.ground.μ] A := by
    filter_upwards [hCa] with ω hω
    apply propext
    change (ω ∈ A ∧ ω ∈ C) ↔ ω ∈ A
    rw [hω]
    simp only [mem_univ,and_true]
  have hb : (A ∩ C) ∩ (drawCertificate n P σs E τ)ᶜ=ᵐ[E.ground.μ]
      A ∩ (drawCertificate n P σs E τ)ᶜ := by
    filter_upwards [he] with ω hω
    change ((ω ∈ A ∩ C) ∧ _)=((ω ∈ A) ∧ _)
    rw [hω]
  refine ⟨by simpa only [measureReal_congr he,measureReal_congr hb] using hc,?_⟩
  filter_upwards [hn,hCa] with ω hω hca ha
  exact hω ⟨⟨ha.1,by simp only [hca,mem_univ]⟩,ha.2⟩

/-- The ordinary-block price uses only the original rows on this actual
window. No global cap on the experiment's other modes is required. -/
theorem ordinary_certificate_price_general_ae (n : ℕ) (P : EnvelopeParameters n) {σs : ℝ}
    (hs : P.parameters.σ ≤ σs)
    (E : StateExperiment Ω (n+4) 2 Unit Unit (PageFamily.Coord (n+4)))
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime E.ground.filtration
      (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (hH : ∀ᵐ ω ∂E.ground.μ,τ ω+1 ≤ E.horizon)
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A)
    (hcap : ∀ᵐ ω ∂E.ground.μ,ω∈A → ∀ s : ℝ≥0,τ ω<s → s≤τ ω+1 → ∀ d,
      ∑ j,(E.ownLoading ω s (pricedRows n d) j)^2≤
        (modeCap n P.parameters.σ σs false d)^2) :
    E.ground.μ.real (A ∩ E.ownExcursion (pricedRows n) (pricedBudget n P.K) τ 1) ≤
      ordinaryPrice n P.K P.parameters.σ*E.ground.μ.real A := by
  obtain ⟨C,hC,hCa,hCi⟩ := full_measure_at_cut E hτ hcap
  have hc := mode_failure_local n P hs E false hτ hH (hA.inter hC)
    (fun ω hω ↦ hCi ω hω.2 hω.1)
  have he : A ∩ C=ᵐ[E.ground.μ] A := by
    filter_upwards [hCa] with ω hω
    apply propext
    change (ω ∈ A ∧ ω ∈ C) ↔ ω ∈ A
    rw [hω]
    simp only [mem_univ,and_true]
  have hb : (A ∩ C) ∩ E.ownExcursion (pricedRows n) (pricedBudget n P.K) τ 1=ᵐ[E.ground.μ]
      A ∩ E.ownExcursion (pricedRows n) (pricedBudget n P.K) τ 1 := by
    filter_upwards [he] with ω hω
    change ((ω ∈ A ∩ C) ∧ _)=((ω ∈ A) ∧ _)
    rw [hω]
  simpa only [measureReal_congr he,measureReal_congr hb,Bool.false_eq_true,ite_false] using hc

/-- Complete ordinary exit at primitive-coefficient scope. Its success is
proved from the entering envelope and the separately priced innovation event. -/
theorem ordinary_certificate_native_general (n : ℕ) (P : EnvelopeParameters n)
    (E : StateExperiment Ω (n+4) 2 Unit Unit (PageFamily.Coord (n+4)))
    (hdata : ∀ ω,(E.supportHistory ω).data=P.parameters.mind.drift)
    (hreads : ∀ ω,(E.supportHistory ω).reads=P.parameters.mind.reads)
    (hpause : ∀ ω,(E.supportHistory ω).pause=P.parameters.mind.pause)
    (τ : Ω → ℝ≥0) (hH : ∀ᵐ ω ∂E.ground.μ,τ ω+1 ≤ E.horizon)
    (k : Ω → ℕ) (previous correct : Ω → Fin (n+4)) (A : Set Ω)
    (hentry : ∀ᵐ ω ∂E.ground.μ,ω ∈ A → Entry n P (E.supportHistory ω) (τ ω))
    (hevent : ∀ᵐ ω ∂E.ground.μ,ω ∈ A →
      (((E.supportHistory ω).native E.horizon false).search (k ω)).event=
        some ((τ ω : ℝ),previous ω))
    (hcode : ∀ᵐ ω ∂E.ground.μ,ω ∈ A → ∀ t ∈ Icc (0 : ℝ) 1,
      ∃ fg : Finset (Fin (n+4)),1 ≤ fg.card ∧ fg.card ≤ 2 ∧
        (E.supportHistory ω).input ((τ ω : ℝ)+t)=sensoryCode n fg)
    (hinput : ∀ᵐ ω ∂E.ground.μ,ω ∈ A → ∀ t ∈ Ioc (0 : ℝ) 1,
      (E.supportHistory ω).input ((τ ω : ℝ)+t)=sensoryCode n {correct ω}) :
    ∀ᵐ ω ∂E.ground.μ,ω ∈ A ∩
      (E.ownExcursion (pricedRows n) (pricedBudget n P.K) τ 1)ᶜ →
        ordinaryExit n P E τ k correct ω := by
  filter_upwards [physicalBrownian_good_ae E.own.data.toPhysicalNoiseData,hH,
    hentry,hevent,hcode,hinput] with ω hg hh he hv hc hi hω
  exact ordinary_block n P (E.supportHistory ω) (hdata ω) (hreads ω) (hpause ω) (τ ω).coe_nonneg
    (he hω.1) (innovation_of_no_excursion n P E τ hg hω.2) (hc hω.1)
    (correct ω) (hi hω.1) E.horizon (by exact_mod_cast hh) (k ω) (previous ω) (hv hω.1)

end
end MindFormal.A695LogicPaper.PrivatePaper
