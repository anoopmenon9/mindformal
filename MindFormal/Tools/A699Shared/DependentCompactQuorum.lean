import MindFormal.Tools.A699Shared.QuorumCounts
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

/-- The count argument for correlated comparison paths. Any proved
guarded lower estimate may replace the endpoint marginal; any proved
individual-passage upper estimate may replace the upper marginal. -/
theorem dependent_compact_quorum_bounds {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (H : ℝ≥0)
    (X : I → Ω → C(HorizonTime (H : ℝ), ℝ)) (hX : ∀ i, Measurable (X i))
    (b : I → ℝ) {m : ℕ} (hm : 0 < m) (hN : m ≤ Fintype.card I) :
    max 0 ((∑ i, μ.real {ω | b i ≤ X i ω ⟨H, H.coe_nonneg, le_rfl⟩}) - ((m : ℝ) - 1)) /
      (Fintype.card I - m + 1 : ℝ) ≤ μ.real {ω | compactQuorum (fun i ↦ X i ω) b m} ∧
    μ.real {ω | compactQuorum (fun i ↦ X i ω) b m} ≤
      min 1 ((∑ i, μ.real {ω | compactFirstHit H.coe_nonneg (b i) (X i ω) ≤ H}) / m) := by
  have hs := quorum_count_sandwich H X b m
  refine ⟨(count_probability_lower μ _ ?_ hN).trans (measureReal_mono hs.1),
    (measureReal_mono hs.2).trans (count_probability_upper μ _ ?_ hm)⟩
  · intro i
    exact measurableSet_le measurable_const ((ContinuousMap.measurable_eval _).comp (hX i))
  · intro i
    exact measurableSet_le ((compactFirstHit_measurable H.coe_nonneg (b i)).comp (hX i))
      measurable_const

end
end MindFormal.A699Shared
