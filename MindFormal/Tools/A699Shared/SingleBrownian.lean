import MindFormal.Tools.BrownianFiltration
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- A chosen original Brownian coordinate remains Brownian relative to
the entire original filtration, including every other source and entering
history. Selecting this coordinate discards no information from that
filtration and makes no independence claim about its state-dependent row. -/
theorem single_source_filtration {Ω J : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
    {B : J → ℝ≥0 → Ω → ℝ} (hB : BrownianFiltration μ ℱ B) (j : J) :
    BrownianFiltration μ ℱ (fun _ : Unit ↦ B j) := by
  refine ⟨fun _ ↦ hB.brownian j, fun _ ↦ hB.adapted j, iIndepFun.of_subsingleton, ?_⟩
  intro s
  let F : (J × ℝ≥0 → ℝ) → Unit × ℝ≥0 → ℝ := fun v p ↦ v (j, p.2)
  have hm : Measurable F := Measurable.of_eval fun p ↦ measurable_pi_apply (j, p.2)
  change Indep (ℱ s) (MeasurableSpace.comap
    (F ∘ (fun ω p ↦ B p.1 (s + p.2) ω - B p.1 s ω)) inferInstance) μ
  rw [← MeasurableSpace.comap_comp]
  exact indep_of_indep_of_le_right (hB.future_independent s)
    (MeasurableSpace.comap_mono hm.comap_le)

end
end MindFormal.A699Shared
