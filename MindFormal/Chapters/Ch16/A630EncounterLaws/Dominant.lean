import MindTag
import MindFormal.Run.A640Standards.MenuLaw
import MindFormal.Tools.A630EncounterLaws.Dominant

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A630EncounterLaws
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A640Standards
open NativeRows MenuGames
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

/-- OM2 section 3: for a constant binary dominant gap, the training
baseline bias is retained, the best-offset fit is half its absolute
value, and calibration requires the two conditional baseline means to
agree. The specified response has a unique product fixed point with the
displayed probit coordinate. Actual training/free laws come from the
complete experiment; exact labels retain the no-missing-act tests. -/
@[clause "19.15" 18]
theorem result_19_15_18_L631
    {Ω A J X : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace X]
    [Fintype A] {N n : A → ℕ} {V Λ : A → Type*}
    [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
    {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
    (E : CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB)
    (training free : EncounterProtocol (Ω:=Ω) (A:=A) (N:=N) (n:=n)
      (V:=V) (Λ:=Λ) (X:=X))
    (πT πF : Measure X) [IsProbabilityMeasure πT] [IsProbabilityMeasure πF]
    {C : A → Type*} [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)] [∀ i, LinearOrder (C i)]
    (decode : (i : A) → Fin (N i) → Option (C i))
    (posT : 0 < (training.marks E πT).accepted Prod.fst)
    (posF : 0 < (free.marks E πF).accepted Prod.fst) (fallback : (i : A) → C i)
    (u : A → ((j : A) → C j) → ℝ) (learned : (i : A) → C i → ℝ)
    (best other : (i : A) → C i) (distinct : ∀ i, best i ≠ other i)
    (cover : ∀ i a, a=best i ∨ a=other i)
    (positive : ∀ i, 0 < (training.menuLaw E πT decode posT fallback).marginal i (best i))
    (Δ : A → ℝ)
    (gap : ∀ i s, u i (Function.update s i (best i))=
      Δ i+u i (Function.update s i (other i))) (σ : A → ℝ≥0) (hs : ∀ i, 0 < σ i)
    (acquired : ∀ i a b, learned i a-learned i b=
      experienced (training.menuLaw E πT decode posT fallback) u i a-
        experienced (training.menuLaw E πT decode posT fallback) u i b) :
    let T := training.menuLaw E πT decode posT fallback
    let F := free.menuLaw E πF decode posF fallback
    (∀ i, experienced T u i (best i)-experienced T u i (other i)=
      Δ i+conditionalMean T i (best i) (fun s ↦ u i (Function.update s i (other i)))-
        conditionalMean T i (other i) (fun s ↦ u i (Function.update s i (other i))) ∧
      F.payoff u i (best i)-F.payoff u i (other i)=Δ i ∧
      fit (learned i) (F.payoff u i)=
        |conditionalMean T i (best i) (fun s ↦ u i (Function.update s i (other i)))-
          conditionalMean T i (other i) (fun s ↦ u i (Function.update s i (other i)))|/2 ∧
      (fit (learned i) (F.payoff u i)=0 ↔
        conditionalMean T i (best i) (fun s ↦ u i (Function.update s i (other i)))=
          conditionalMean T i (other i) (fun s ↦ u i (Function.update s i (other i))))) ∧
    (∃ Q : Law A C, Quantal Q u (fun i ↦ Quantal.response (gaussianErrors (σ i))) ∧
      (∀ S : Law A C, Quantal S u (fun i ↦ Quantal.response (gaussianErrors (σ i))) → S=Q) ∧
      ∀ i, Q.marginal i (best i)=A617Market.normalCDF (Δ i/(Real.sqrt 2*(σ i:ℝ)))) ∧
    (F.Product → (∀ i, F.marginal i=Quantal.response (gaussianErrors (σ i)) (learned i)) →
      ((training.menuInvalid E πT decode ∧ free.menuInvalid E πF decode ∧
        Quantal F u (fun i ↦ Quantal.response (gaussianErrors (σ i)))) ↔
       training.menuInvalid E πT decode ∧ free.menuInvalid E πF decode ∧
       ∀ i, conditionalMean T i (best i) (fun s ↦ u i (Function.update s i (other i)))=
          conditionalMean T i (other i) (fun s ↦ u i (Function.update s i (other i))))) := by
  let T := training.menuLaw E πT decode posT fallback
  let F := free.menuLaw E πF decode posF fallback
  have hc (i : A) := dominant_calibration T F u learned i (best i) (other i)
    (cover i) (positive i) (Δ i) (gap i) (acquired i (best i) (other i))
  refine ⟨hc,dominant_unique_qre T u best other distinct cover positive Δ gap σ hs,?_⟩
  intro product played
  have h := experience_gaussian_fit T F u learned σ hs acquired
  have hq : Quantal F u (fun i ↦ Quantal.response (gaussianErrors (σ i))) ↔
      ∀ i, fit (learned i) (F.payoff u i)=0 := by
    exact (learned_quantal_iff T F u learned σ hs acquired product played).trans h.1.symm
  rw [hq]
  simp only [(hc _).2.2.2]
  rfl

end
end MindFormal.A630EncounterLaws
