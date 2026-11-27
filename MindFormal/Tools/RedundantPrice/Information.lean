import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.RedundantPrice
noncomputable section
open Set MeasureTheory

/-- A retained record and a known measurable copy generate exactly its original information. -/
theorem information_eq {Ω Z Y : Type*} [MeasurableSpace Z] [MeasurableSpace Y]
    (record : Ω → Z) (copy : Z → Y) (hc : Measurable copy) :
    (inferInstance : MeasurableSpace (Z × Y)).comap (fun ω ↦ (record ω,copy (record ω)))=
      (inferInstance : MeasurableSpace Z).comap record := by
  apply le_antisymm
  · exact MeasurableSpace.comap_le_comap_of_eq_comp (fun z ↦ (z,copy z))
      (measurable_id.prodMk hc) rfl
  · exact MeasurableSpace.comap_le_comap_of_eq_comp Prod.fst measurable_fst rfl

/-- Beliefs μ, feasible set A and payoff family are fixed. Their conditional objective and
all maximizers coincide; uniqueness therefore preserves the actual selected optimum. -/
theorem fixed_conditional_optimum {Ω Z Y Action : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace Y]
    (μ : Measure Ω) (record : Ω → Z) (copy : Z → Y) (hc : Measurable copy)
    (A : Set Action) (payoff : Action → Ω → ℝ) (ω : Ω) (a : Action)
    (ha : a ∈ A) (hbest : ∀ b ∈ A,
      μ[payoff b | (inferInstance : MeasurableSpace Z).comap record] ω ≤
        μ[payoff a | (inferInstance : MeasurableSpace Z).comap record] ω)
    (hunique : ∀ b ∈ A,
      μ[payoff a | (inferInstance : MeasurableSpace Z).comap record] ω ≤
        μ[payoff b | (inferInstance : MeasurableSpace Z).comap record] ω → b=a) :
    ∃! b, b ∈ A ∧ ∀ c ∈ A,
      μ[payoff c | (inferInstance : MeasurableSpace (Z × Y)).comap
        (fun η ↦ (record η,copy (record η)))] ω ≤
      μ[payoff b | (inferInstance : MeasurableSpace (Z × Y)).comap
        (fun η ↦ (record η,copy (record η)))] ω := by
  rw [information_eq record copy hc]
  exact ⟨a,⟨ha,hbest⟩,fun b hb ↦ hunique b hb.1 (hb.2 a ha)⟩

end
end MindFormal.RedundantPrice
