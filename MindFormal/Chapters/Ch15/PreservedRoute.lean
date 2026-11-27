import MindFormal.Run.EncounterKernel
set_option linter.style.header false

namespace MindFormal.Transactions
noncomputable section
open MeasureTheory ProbabilityTheory

/-- Conditional composition on complete history instruments. No Markov
property of the physical state, independence, or settlement chance is assumed.
The preservation conditions concern the actual conditional marked steps. -/
theorem preserved_route_laws {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    (mu : Bool → Measure Ω) [∀ o, IsProbabilityMeasure (mu o)]
    (history : Bool → ℕ → Ω → X) (hm : ∀ o k, Measurable (history o k))
    (start : (mu false).map (history false 0) = (mu true).map (history true 0))
    (steps : ∀ k, ∀ᵐ x ∂(mu false).map (history false k),
      encounterKernel (mu false) (history false k) (history false (k + 1)) x =
        encounterKernel (mu true) (history true k) (history true (k + 1)) x) :
    ∀ k, (mu false).map (history false k) = (mu true).map (history true k) := by
  intro k
  induction k with
  | zero => exact start
  | succ k ih =>
    rw [← condDistrib_comp_map (hm false k).aemeasurable (hm false (k + 1)).aemeasurable,
      ← condDistrib_comp_map (hm true k).aemeasurable (hm true (k + 1)).aemeasurable]
    change encounterKernel (mu false) (history false k) (history false (k + 1)) ∘ₘ
      (mu false).map (history false k) =
        encounterKernel (mu true) (history true k) (history true (k + 1)) ∘ₘ
          (mu true).map (history true k)
    rw [Measure.comp_congr (steps k), ih]

/-- A common causal implementation read after any finite number of the
preserved steps has the same full distribution, including disagreement. -/
theorem preserved_settlement_law {Ω X Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X] [MeasurableSpace Y]
    (mu : Bool → Measure Ω) [∀ o, IsProbabilityMeasure (mu o)]
    (history : Bool → ℕ → Ω → X) (hm : ∀ o k, Measurable (history o k))
    (start : (mu false).map (history false 0) = (mu true).map (history true 0))
    (steps : ∀ k, ∀ᵐ x ∂(mu false).map (history false k),
      encounterKernel (mu false) (history false k) (history false (k + 1)) x =
        encounterKernel (mu true) (history true k) (history true (k + 1)) x)
    (k : ℕ) (settlement : X → Y) (hs : Measurable settlement) :
    (mu false).map (settlement ∘ history false k) =
      (mu true).map (settlement ∘ history true k) := by
  rw [← Measure.map_map hs (hm false k), ← Measure.map_map hs (hm true k),
    preserved_route_laws mu history hm start steps k]

end
end MindFormal.Transactions
