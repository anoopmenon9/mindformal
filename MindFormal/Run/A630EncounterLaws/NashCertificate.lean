import MindFormal.Run.A640Standards.MenuLaw
import MindFormal.Tools.A630EncounterLaws.NashCertificate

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
  (p : EncounterProtocol (Ω:=Ω) (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) (X:=X))
  (π : Measure X) [IsProbabilityMeasure π]
  {C : A → Type*} [∀ i, Fintype (C i)]
  (decode : (i : A) → Fin (N i) → Option (C i))

def nativeMenuMass : ((i : A) → Option (C i)) → ℝ :=
  (p.marks E π).price Prod.fst (EncounterProtocol.menuRead decode)

theorem nativeMenuMass_probability (positive : 0 < (p.marks E π).accepted Prod.fst) :
    FiniteDecision.Probability (nativeMenuMass E p π decode) :=
  (p.marks E π).accepted_price_normalized _ _ positive

end
end MindFormal.A630EncounterLaws
