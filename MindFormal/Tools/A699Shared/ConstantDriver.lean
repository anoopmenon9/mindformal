import MindFormal.Tools.A699Shared.ConstantRows
import MindFormal.Tools.ScalarOU
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

/-- A continuous measurable realization of a constant finite original
noise row on a compact horizon. Modification only repairs the null set on
which the original Brownian paths need not be continuous. -/
def constantDriver (hB : BrownianFiltration μ ℱ B) (r : J → ℝ)
    (H : ℝ≥0) (ω : Ω) : C(HorizonTime (H : ℝ), ℝ) :=
  ⟨fun t ↦ ∑ j, r j *
    ((hB.brownian j).toIsPreBrownianReal.mk (B j) t.val.toNNReal ω -
      (hB.brownian j).toIsPreBrownianReal.mk (B j) 0 ω), by
    apply continuous_finsetSum
    intro j _
    exact continuous_const.mul
      ((((hB.brownian j).toIsPreBrownianReal.continuous_mk ω).comp
        (continuous_real_toNNReal.comp continuous_subtype_val)).sub continuous_const)⟩

theorem constantDriver_measurable (hB : BrownianFiltration μ ℱ B)
    (r : J → ℝ) (H : ℝ≥0) : Measurable (constantDriver hB r H) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  apply Finset.measurable_sum
  intro j _
  exact measurable_const.mul
    (((hB.brownian j).toIsPreBrownianReal.measurable_mk t.val.toNNReal).sub
      ((hB.brownian j).toIsPreBrownianReal.measurable_mk 0))

/-- Simultaneous equality with the actual original source increments;
no law or scalar replacement is postulated. -/
theorem constantDriver_original (hB : BrownianFiltration μ ℱ B)
    (r : J → ℝ) (H : ℝ≥0) : ∀ᵐ ω ∂μ, ∀ t : HorizonTime (H : ℝ),
    constantDriver hB r H ω t = ∑ j, r j * (B j t.val.toNNReal ω - B j 0 ω) := by
  filter_upwards [ae_all_iff.mpr fun j ↦ (hB.brownian j).mk_ae_forall_eq] with ω he t
  apply Finset.sum_congr rfl
  intro j _
  rw [he j, he j]

end
end MindFormal.A699Shared
