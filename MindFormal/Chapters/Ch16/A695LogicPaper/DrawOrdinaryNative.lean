import MindFormal.Chapters.Ch16.A695LogicPaper.DrawAlmostSure
import MindFormal.Chapters.Ch16.A695LogicPaper.DrawPrices

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.PrivatePaper
noncomputable section
open Set MeasureTheory ProbabilityTheory A595Paper Logic.L82.Paper
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

def ordinaryExit (n : ℕ) (P : EnvelopeParameters n)
    (E : StateExperiment Ω (n+4) 2 Unit Unit (PageFamily.Coord (n+4)))
    (τ : Ω → ℝ≥0) (k : Ω → ℕ) (correct : Ω → Fin (n+4)) (ω : Ω) : Prop :=
  Entry n P (E.supportHistory ω) ((τ ω : ℝ)+1) ∧
    ((((E.supportHistory ω).native E.horizon false).search (k ω+1)).event=
      some ((τ ω : ℝ)+1,correct ω)) ∧
    (1/5 : ℝ) ≤ (E.supportHistory ω).x ((τ ω : ℝ)+1) (correct ω) ∧
    ∀ i,i≠correct ω → ¬ (1/5 : ℝ) ≤ (E.supportHistory ω).x ((τ ω : ℝ)+1) i

/-- The ordinary operation on the Draw-capable mind, using the very same
continuing state and original drivers. The conditional price is the ordinary
row price because the actual one-foreground display turns the Draw amplitude off. -/
theorem conditional_native_ordinary (n : ℕ) (P : EnvelopeParameters n) {σs : ℝ}
    (hs : P.parameters.σ ≤ σs)
    (E : StateExperiment Ω (n+4) 2 Unit Unit (PageFamily.Coord (n+4)))
    (hmind : E.mind=drawMind P σs)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime E.ground.filtration
      (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (hH : ∀ᵐ ω ∂E.ground.μ,τ ω+1 ≤ E.horizon)
    (k : Ω → ℕ) (previous correct : Ω → Fin (n+4))
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A)
    (hentry : ∀ᵐ ω ∂E.ground.μ,ω ∈ A → Entry n P (E.supportHistory ω) (τ ω))
    (hevent : ∀ᵐ ω ∂E.ground.μ,ω ∈ A →
      (((E.supportHistory ω).native E.horizon false).search (k ω)).event=
        some ((τ ω : ℝ),previous ω))
    (hcode : ∀ᵐ ω ∂E.ground.μ,ω ∈ A → ∀ t ∈ Icc (0 : ℝ) 1,
      ∃ fg : Finset (Fin (n+4)),1 ≤ fg.card ∧ fg.card ≤ 2 ∧
        (E.supportHistory ω).input ((τ ω : ℝ)+t)=sensoryCode n fg)
    (hinput : ∀ᵐ ω ∂E.ground.μ,ω ∈ A → ∀ t ∈ Ioc (0 : ℝ) 1,
      (E.supportHistory ω).input ((τ ω : ℝ)+t)=sensoryCode n {correct ω}) :
    E.ground.μ.real (A ∩ {ω | ¬ ordinaryExit n P E τ k correct ω}) ≤
      ordinaryPrice n P.K P.parameters.σ*E.ground.μ.real A := by
  let := E.ground.probability
  have hQ : ∀ᵐ ω ∂E.ground.μ,
      E.own.data.toPhysicalNoiseData.Good ω ∧ τ ω+1 ≤ E.horizon ∧
      (ω ∈ A → Entry n P (E.supportHistory ω) (τ ω) ∧
        (((E.supportHistory ω).native E.horizon false).search (k ω)).event=
          some ((τ ω : ℝ),previous ω) ∧
        (∀ t ∈ Icc (0 : ℝ) 1,∃ fg : Finset (Fin (n+4)),
          1 ≤ fg.card ∧ fg.card ≤ 2 ∧
            (E.supportHistory ω).input ((τ ω : ℝ)+t)=sensoryCode n fg) ∧
        ∀ t ∈ Ioc (0 : ℝ) 1,
          (E.supportHistory ω).input ((τ ω : ℝ)+t)=sensoryCode n {correct ω}) := by
    filter_upwards [physicalBrownian_good_ae E.own.data.toPhysicalNoiseData,
      hH,hentry,hevent,hcode,hinput] with ω hg hh he hv hc hi
    exact ⟨hg,hh,fun hω ↦ ⟨he hω,hv hω,hc hω,hi hω⟩⟩
  obtain ⟨C,hC,hCa,hgood⟩ := full_measure_at_cut E hτ hQ
  let B := E.ownExcursion (pricedRows n) (pricedBudget n P.K) τ 1
  have hc := mode_failure n P hs E hmind false hτ hH (hA.inter hC) ?_
  · have hsub : (A ∩ C) ∩ {ω | ¬ ordinaryExit n P E τ k correct ω} ⊆
        (A ∩ C) ∩ B := by
      rintro ω ⟨hω,hbad⟩
      refine ⟨hω,?_⟩
      by_contra hn
      have hg := hgood ω hω.2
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
      exact hbad (ordinary_block n P (E.supportHistory ω) hd hr hp
        (τ ω).coe_nonneg (hg.2.2 hω.1).1
        (innovation_of_no_excursion n P E τ hg.1 hn)
        (hg.2.2 hω.1).2.2.1 (correct ω) (hg.2.2 hω.1).2.2.2
        E.horizon (by exact_mod_cast hg.2.1) (k ω) (previous ω) (hg.2.2 hω.1).2.1)
    have hb := (measureReal_mono hsub).trans hc
    have heq : A ∩ C=ᵐ[E.ground.μ] A := by
      filter_upwards [hCa] with ω hω
      change ((ω ∈ A) ∧ (ω ∈ C))=(ω ∈ A)
      rw [hω]
      simp only [Set.mem_univ,and_true]
    have hbad : (A ∩ C) ∩ {ω | ¬ ordinaryExit n P E τ k correct ω}=ᵐ[E.ground.μ]
        A ∩ {ω | ¬ ordinaryExit n P E τ k correct ω} := by
      filter_upwards [heq] with ω hω
      change ((ω ∈ A ∩ C) ∧ _)=((ω ∈ A) ∧ _)
      rw [hω]
    simpa only [measureReal_congr heq,measureReal_congr hbad,Bool.false_eq_true,ite_false]
      using hb
  · intro ω hω s hs0 hs1
    have ht : (s : ℝ)-(τ ω : ℝ) ∈ Ioc (0 : ℝ) 1 := by
      refine ⟨sub_pos.mpr (by exact_mod_cast hs0),?_⟩
      have hh : (s : ℝ) ≤ (τ ω : ℝ)+1 := by exact_mod_cast hs1
      linarith
    refine ⟨{correct ω},by simp,?_⟩
    have hi := ((hgood ω hω.2).2.2 hω.1).2.2.2 _ ht
    simpa only [add_sub_cancel] using hi

end
end MindFormal.A695LogicPaper.PrivatePaper
