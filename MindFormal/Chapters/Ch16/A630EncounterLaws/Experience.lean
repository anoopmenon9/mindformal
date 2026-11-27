import MindTag
import MindFormal.Run.A640Standards.MenuLaw
import MindFormal.Tools.A630EncounterLaws.Experience

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A630EncounterLaws
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A640Standards
open NativeRows MenuGames
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω A J X : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace X]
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

/-- OM2 section 3: the scalar fixed-calendar acquisition's actual
own-act-conditioned payoff contrasts must match subsequent free-play
contrasts. Their equality is equivalent to zero best-offset fit and to
identical specified Gaussian responses at the fixed positive scales.
Both training and free laws are read from the same complete native
experiment; no independence of training opponents is imposed. -/
@[clause "19.15" 17]
theorem result_19_15_17_L631 (u : A → ((j : A) → C j) → ℝ)
    (learned : (i : A) → C i → ℝ) (σ : A → ℝ≥0) (positive : ∀ i, 0 < σ i)
    (acquired : ∀ i a b, learned i a-learned i b=
      experienced (training.menuLaw E πT decode posT fallback) u i a-
        experienced (training.menuLaw E πT decode posT fallback) u i b) :
    ((training.menuInvalid E πT decode ∧ free.menuInvalid E πF decode ∧
      ∀ i, fit (learned i) ((free.menuLaw E πF decode posF fallback).payoff u i)=0) ↔
      training.menuInvalid E πT decode ∧ free.menuInvalid E πF decode ∧
      ∀ i a b, experienced (training.menuLaw E πT decode posT fallback) u i a-
        experienced (training.menuLaw E πT decode posT fallback) u i b=
        (free.menuLaw E πF decode posF fallback).payoff u i a-
          (free.menuLaw E πF decode posF fallback).payoff u i b) ∧
    ((∀ i, Quantal.response (gaussianErrors (σ i)) (learned i)=
      Quantal.response (gaussianErrors (σ i))
        ((free.menuLaw E πF decode posF fallback).payoff u i)) ↔
      ∀ i, fit (learned i) ((free.menuLaw E πF decode posF fallback).payoff u i)=0) ∧
    ((free.menuLaw E πF decode posF fallback).Product →
      (∀ i, (free.menuLaw E πF decode posF fallback).marginal i=
        Quantal.response (gaussianErrors (σ i)) (learned i)) →
      ((training.menuInvalid E πT decode ∧ free.menuInvalid E πF decode ∧
        Quantal (free.menuLaw E πF decode posF fallback) u
          (fun i ↦ Quantal.response (gaussianErrors (σ i)))) ↔
       training.menuInvalid E πT decode ∧ free.menuInvalid E πF decode ∧
       ∀ i a b, experienced (training.menuLaw E πT decode posT fallback) u i a-
        experienced (training.menuLaw E πT decode posT fallback) u i b=
        (free.menuLaw E πF decode posF fallback).payoff u i a-
          (free.menuLaw E πF decode posF fallback).payoff u i b)) := by
  have h := experience_gaussian_fit (training.menuLaw E πT decode posT fallback)
    (free.menuLaw E πF decode posF fallback) u learned σ positive acquired
  refine ⟨by simp only [h.1],h.2,?_⟩
  intro product played
  rw [learned_quantal_iff _ _ u learned σ positive acquired product played]

end
end MindFormal.A630EncounterLaws
