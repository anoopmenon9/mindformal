import MindFormal.Tools.A699Shared.QuorumEdges
import MindFormal.Tools.A699Shared.RaceInitial
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- At deadline zero the comparison quorum has exactly its entering
state's zero-or-one probability, including already-high members. -/
theorem sourceQuorumProbability_initial {Ω I : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {B : I → ℝ≥0 → Ω → ℝ} (hB : BrownianFiltration μ ℱ B) (ν : ℝ≥0)
    (T : I → ℝ → ℝ) (hT : ∀ i, IntervalIntegrable (T i) volume 0 (0 : ℝ≥0))
    (start χ b : I → ℝ) (hs : ∀ i, 0 ≤ start i) (m : ℕ) :
    sourceQuorumProbability hB 0 ν T hT start χ b m =
      @ite ℝ (∃ s : Finset I, s.card = m ∧ ∀ i ∈ s, b i ≤ start i)
        (Classical.propDecidable _) 1 0 := by
  classical
  apply probability_of_ae_iff
  apply Filter.Eventually.of_forall
  intro ω
  constructor
  · rintro ⟨t, s, hc, hb⟩
    have ht : t = ⟨0, le_rfl, le_rfl⟩ := Subtype.ext (le_antisymm t.property.2 t.property.1)
    refine ⟨s, hc, fun i hi ↦ ?_⟩
    have h := hb i hi
    rw [ht] at h
    rwa [movingScalar_initial (0 : ℝ≥0).coe_nonneg ν (T i) (hT i) (hs i)] at h
  · rintro ⟨s, hc, hb⟩
    refine ⟨⟨0, le_rfl, le_rfl⟩, s, hc, fun i hi ↦ ?_⟩
    rw [movingScalar_initial (0 : ℝ≥0).coe_nonneg ν (T i) (hT i) (hs i)]
    exact hb i hi

end
end MindFormal.A699Shared
