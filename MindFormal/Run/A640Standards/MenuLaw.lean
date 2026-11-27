import MindFormal.Run.A640Standards.Encounter
import MindFormal.Tools.A640Standards.MenuGames

set_option linter.style.header false

namespace MindFormal.A640Standards.NativeRows.EncounterProtocol
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω A J X : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace X]
  [Fintype A] {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
  (p : EncounterProtocol (Ω := Ω) (A := A) (N := N) (n := n)
    (V := V) (Λ := Λ) (X := X))
  (π : Measure X) [IsProbabilityMeasure π]
  {C : A → Type*} [∀ i, Fintype (C i)]
  (decode : (i : A) → Fin (N i) → Option (C i))

def menuRead (r : NativeMark A N Unit) (i : A) : Option (C i) :=
  (r.2.1 i).bind (decode i)

def menuInvalid : Prop :=
  ∀ s : (i : A) → Option (C i), (∃ i, s i=none) →
    (p.marks E π).price Prod.fst (menuRead decode) s=0

/-- The native complete free law. The fallback is used only to state
the probability law before testing the separately retained invalid mass. -/
def menuLaw (positive : 0 < (p.marks E π).accepted Prod.fst)
    (fallback : (i : A) → C i) : MenuGames.Law A C where
  joint := (p.marks E π).price Prod.fst (fun r i ↦ (menuRead decode r i).getD (fallback i))
  probability := (p.marks E π).accepted_price_normalized _ _ positive

end
end MindFormal.A640Standards.NativeRows.EncounterProtocol
