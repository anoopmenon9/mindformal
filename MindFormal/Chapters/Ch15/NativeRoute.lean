import MindFormal.Chapters.Ch15.PreservedRoute
import MindFormal.Run.SupportRecords
set_option linter.style.header false

namespace MindFormal.Transactions
noncomputable section
open MeasureTheory ProbabilityTheory

local instance NativeRoute_groundProbability {Ω T Λ J : Type*} [MeasurableSpace Ω] {N n : ℕ}
    [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) : IsProbabilityMeasure E.ground.μ :=
  E.ground.probability

/-- Preservation of the relevant conditional marked histories and the common
implementation route preserves settlement, including the disagreement mark.
The histories are measurable instruments on the original experiments. -/
theorem native_route_settlement_law {Ω X Y T Λ J : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] {N n : ℕ} [Fintype T] [Fintype Λ] [Fintype J]
    (E : Bool → StateExperiment Ω N n T Λ J)
    (history : Bool → ℕ → Ω → X) (hm : ∀ o k, Measurable (history o k))
    (start : (E false).ground.μ.map (history false 0) =
      (E true).ground.μ.map (history true 0))
    (steps : ∀ k, ∀ᵐ x ∂(E false).ground.μ.map (history false k),
      encounterKernel (E false).ground.μ (history false k) (history false (k + 1)) x =
        encounterKernel (E true).ground.μ (history true k) (history true (k + 1)) x)
    (k : ℕ) (settlement : X → Y) (hs : Measurable settlement) :
    (E false).ground.μ.map (settlement ∘ history false k) =
      (E true).ground.μ.map (settlement ∘ history true k) := by
  exact preserved_settlement_law (fun o ↦ (E o).ground.μ) history hm start steps
    k settlement hs

end
end MindFormal.Transactions
