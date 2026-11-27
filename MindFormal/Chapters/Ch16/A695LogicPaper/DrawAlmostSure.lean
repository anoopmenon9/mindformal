import MindFormal.Chapters.Ch16.A695LogicPaper.DrawNative
import MindFormal.Run.A695LogicPaper.DrawFullMeasure

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.PrivatePaper
noncomputable section
open Set MeasureTheory ProbabilityTheory A595Paper Logic.L82.Paper
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The same uniform native bound, with the original run's usual null
exceptional sets. Completion removes those sets in the entering sigma-field;
no successful block or fresh-world redraw is assumed. -/
theorem conditional_native_draw_ae (n : ℕ) (P : EnvelopeParameters n) {σs : ℝ}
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
      (E.supportHistory ω).input ((τ ω : ℝ)+t)=
        sensoryCode n ({1,2} : Finset (Fin (n+4)))) :
    E.ground.μ.real (A ∩ {ω |
      actualBit (E.supportHistory ω) ((τ ω : ℝ)+1)≠
          decide (0<comparison n P σs E τ ω) ∨ ¬ drawExit n P E τ k ω}) ≤
      couplingPrice n P σs*E.ground.μ.real A := by
  have hQ : ∀ᵐ ω ∂E.ground.μ,ω ∈ A →
      Entry n P (E.supportHistory ω) (τ ω) ∧
      (((E.supportHistory ω).native E.horizon false).search (k ω)).event=
        some ((τ ω : ℝ),previous ω) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,∃ fg : Finset (Fin (n+4)),
        1 ≤ fg.card ∧ fg.card ≤ 2 ∧
          (E.supportHistory ω).input ((τ ω : ℝ)+t)=sensoryCode n fg) ∧
      (∀ t ∈ Ioc (0 : ℝ) 1,(E.supportHistory ω).input ((τ ω : ℝ)+t)=
        sensoryCode n ({1,2} : Finset (Fin (n+4)))) := by
    filter_upwards [hentry,hevent,hcode,hinput] with ω he hv hc hi hω
    exact ⟨he hω,hv hω,hc hω,hi hω⟩
  obtain ⟨C,hC,hCa,hgood⟩ := full_measure_at_cut E hτ hQ
  have hc := conditional_native_draw n P hs E hmind hτ hH k previous (hA.inter hC)
    (fun ω hω ↦ (hgood ω hω.2 hω.1).1)
    (fun ω hω ↦ (hgood ω hω.2 hω.1).2.1)
    (fun ω hω ↦ (hgood ω hω.2 hω.1).2.2.1)
    (fun ω hω ↦ (hgood ω hω.2 hω.1).2.2.2)
  have heq : A ∩ C=ᵐ[E.ground.μ] A := by
    filter_upwards [hCa] with ω hω
    simp only [Set.mem_inter_iff]
    rw [hω]
    simp only [Set.mem_univ,and_true]
  rw [measureReal_congr heq] at hc
  have hbad : (A ∩ C) ∩ {ω |
      actualBit (E.supportHistory ω) ((τ ω : ℝ)+1)≠
          decide (0<comparison n P σs E τ ω) ∨ ¬ drawExit n P E τ k ω}=ᵐ[E.ground.μ]
      A ∩ {ω |actualBit (E.supportHistory ω) ((τ ω : ℝ)+1)≠
          decide (0<comparison n P σs E τ ω) ∨ ¬ drawExit n P E τ k ω} := by
    filter_upwards [heq] with ω hω
    change ((ω ∈ A ∩ C) ∧ _)=((ω ∈ A) ∧ _)
    rw [hω]
  rwa [measureReal_congr hbad] at hc

end
end MindFormal.A695LogicPaper.PrivatePaper
