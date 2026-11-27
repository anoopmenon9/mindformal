import MindFormal.Chapters.Ch16.A695LogicPaper.DrawNativeCertificate
import MindFormal.Chapters.Ch16.A695LogicPaper.DrawOrdinaryNative

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.PrivatePaper
noncomputable section
open Set MeasureTheory ProbabilityTheory A595Paper Logic.L82.Paper
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Null exceptional paths do not add a price or supply a successful Draw.
The actual display, original-source certificate and native exit remain those
of the given experiment. Completion makes the exceptional set known at entry. -/
theorem draw_certificate_ae (n : ℕ) (P : EnvelopeParameters n) {σs : ℝ}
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
    (hinput : ∀ᵐ ω ∂E.ground.μ,ω ∈ A → ∀ t ∈ Ioc (0 : ℝ) 1,
      (E.supportHistory ω).input ((τ ω : ℝ)+t)=sensoryCode n ({1,2} : Finset (Fin (n+4)))) :
    E.ground.μ.real (A ∩ (drawCertificate n P σs E τ)ᶜ) ≤
        couplingPrice n P σs*E.ground.μ.real A ∧
      ∀ᵐ ω ∂E.ground.μ,ω ∈ A ∩ drawCertificate n P σs E τ →
        drawExit n P E τ k ω ∧ actualBit (E.supportHistory ω) ((τ ω : ℝ)+1)=
          decide (0<comparison n P σs E τ ω) := by
  obtain ⟨C,hC,hCa,hCi⟩ := full_measure_at_cut E hτ hinput
  have hi (ω : Ω) (hω : ω ∈ A ∩ C) : ∀ t ∈ Ioc (0 : ℝ) 1,
      (E.supportHistory ω).input ((τ ω : ℝ)+t)=sensoryCode n ({1,2} : Finset (Fin (n+4))) :=
    hCi ω hω.2 hω.1
  have hiNN (ω : Ω) (hω : ω ∈ A ∩ C) (s : ℝ≥0)
      (hs0 : τ ω<s) (hs1 : s ≤ τ ω+1) :
      (E.supportHistory ω).input s=sensoryCode n ({1,2} : Finset (Fin (n+4))) := by
    have ht : (s : ℝ)-(τ ω : ℝ) ∈ Ioc (0 : ℝ) 1 := by
      refine ⟨sub_pos.mpr (by exact_mod_cast hs0),?_⟩
      have hh : (s : ℝ) ≤ (τ ω : ℝ)+1 := by exact_mod_cast hs1
      linarith
    simpa only [add_sub_cancel] using hi ω hω _ ht
  have hc := draw_certificate_price n P hs E hmind hτ hH (hA.inter hC) hiNN
  have hn := draw_certificate_native n P hs E hmind hτ hH k previous (hA.inter hC)
    (hentry.mono fun _ h hω ↦ h hω.1)
    (hevent.mono fun _ h hω ↦ h hω.1)
    (hcode.mono fun _ h hω ↦ h hω.1) hi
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
  apply hω
  exact ⟨⟨ha.1,by simp only [hca,mem_univ]⟩,ha.2⟩

theorem ordinary_certificate_price_ae (n : ℕ) (P : EnvelopeParameters n) {σs : ℝ}
    (hs : P.parameters.σ ≤ σs)
    (E : StateExperiment Ω (n+4) 2 Unit Unit (PageFamily.Coord (n+4)))
    (hmind : E.mind=drawMind P σs)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime E.ground.filtration
      (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (hH : ∀ᵐ ω ∂E.ground.μ,τ ω+1 ≤ E.horizon)
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A)
    (correct : Ω → Fin (n+4))
    (hinput : ∀ᵐ ω ∂E.ground.μ,ω ∈ A → ∀ t ∈ Ioc (0 : ℝ) 1,
      (E.supportHistory ω).input ((τ ω : ℝ)+t)=sensoryCode n {correct ω}) :
    E.ground.μ.real (A ∩ E.ownExcursion (pricedRows n) (pricedBudget n P.K) τ 1) ≤
      ordinaryPrice n P.K P.parameters.σ*E.ground.μ.real A := by
  obtain ⟨C,hC,hCa,hCi⟩ := full_measure_at_cut E hτ hinput
  have hc := mode_failure n P hs E hmind false hτ hH (hA.inter hC) ?_
  · have he : A ∩ C=ᵐ[E.ground.μ] A := by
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
  · intro ω hω s hs0 hs1
    have ht : (s : ℝ)-(τ ω : ℝ) ∈ Ioc (0 : ℝ) 1 := by
      refine ⟨sub_pos.mpr (by exact_mod_cast hs0),?_⟩
      have hh : (s : ℝ) ≤ (τ ω : ℝ)+1 := by exact_mod_cast hs1
      linarith
    refine ⟨{correct ω},by simp,?_⟩
    have hi := hCi ω hω.2 hω.1 _ ht
    simpa only [add_sub_cancel] using hi

/-- Outside the actual original-row excursion, a continuing ordinary block
constructs its native act and full exit. The display and entering state are
the only block hypotheses; the no-excursion event is priced independently. -/
theorem ordinary_certificate_native (n : ℕ) (P : EnvelopeParameters n) {σs : ℝ}
    (E : StateExperiment Ω (n+4) 2 Unit Unit (PageFamily.Coord (n+4)))
    (hmind : E.mind=drawMind P σs) (τ : Ω → ℝ≥0)
    (hH : ∀ᵐ ω ∂E.ground.μ,τ ω+1 ≤ E.horizon)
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
  exact ordinary_block n P (E.supportHistory ω) hd hr hp (τ ω).coe_nonneg
    (he hω.1) (innovation_of_no_excursion n P E τ hg hω.2) (hc hω.1)
    (correct ω) (hi hω.1) E.horizon (by exact_mod_cast hh) (k ω) (previous ω) (hv hω.1)

end
end MindFormal.A695LogicPaper.PrivatePaper
