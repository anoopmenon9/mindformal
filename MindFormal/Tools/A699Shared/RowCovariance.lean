import MindFormal.Tools.A699Shared.UnitBrownian
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology ItoFiltration GroupsWorld
open scoped NNReal ENNReal

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Countable J]
  {ℱ : Filtration ℝ≥0 mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : J → ℝ≥0 → Ω → ℝ}

theorem rowCont_covariance (hB : BrownianFiltration μ ℱ B) (T t : ℝ≥0)
    (f g : OriginalRow ℱ μ T J) :
    cov[rowCont hB T f t, rowCont hB T g t; μ] = ∫ ω, rowCovPath f g t ω ∂μ := by
  rw [covariance_eq_sub (rowCont_memLp hB T t f) (rowCont_memLp hB T t g),
    rowCont_integral_zero, rowCont_integral_zero, zero_mul, sub_zero]
  have h := (rowCont_product_compensator hB T f g).setIntegral_eq
    (i := 0) (j := t) bot_le MeasurableSet.univ
  simp only [Measure.restrict_univ] at h
  have hz : (∫ ω, rowCont hB T f 0 ω * rowCont hB T g 0 ω - rowCovPath f g 0 ω ∂μ) = 0 := by
    simp [rowCont_zero, rowCovPath, driftPath]
  have hi : Integrable (fun ω ↦ rowCont hB T f t ω * rowCont hB T g t ω) μ :=
    (rowCont_memLp hB T t f).integrable_mul (rowCont_memLp hB T t g)
  rw [hz, integral_sub hi (rowCovPath_integrable f g t)] at h
  exact sub_eq_zero.mp h.symm

end
end MindFormal.A699Shared
