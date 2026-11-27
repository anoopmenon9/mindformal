import MindFormal.Tools.A699Shared.CrossCut
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology ItoFiltration GroupsWorld
open scoped NNReal ENNReal
attribute [local instance] Classical.decEq

variable {Ω J I : Type*} [mΩ : MeasurableSpace Ω] [Finite J]
  {ℱ : Filtration ℝ≥0 mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : J → ℝ≥0 → Ω → ℝ}

theorem rowCont_cutRow (hB : BrownianFiltration μ ℱ B) (T t : ℝ≥0)
    (f : OriginalRow ℱ μ T J) (s : ℝ≥0) :
    rowCont hB T (cutRow T t f) s =ᵐ[μ] rowCont hB T f (min s t) := by
  rw [cutRow, restrictRow_cut_stop]
  exact rowCont_stopSet_at hB T f (isStoppingTime_const ℱ t) s

omit [Finite J] [IsProbabilityMeasure μ] in
theorem orthonormal_unit {T : ℝ≥0} (f : I → OriginalRow ℱ μ T J)
    (hc : ∀ i k, rowCovDensity (f i) (f k) =ᵐ[predMeasure ℱ μ T]
      fun _ ↦ if i = k then 1 else 0) (i : I) :
    rowEnergyDensity (f i) =ᵐ[predMeasure ℱ μ T] fun _ ↦ 1 := by
  simpa only [rowCovDensity_self, ite_true] using hc i i

theorem orthonormal_cut_cross {T : ℝ≥0} (f : I → OriginalRow ℱ μ T J)
    (hc : ∀ i k, rowCovDensity (f i) (f k) =ᵐ[predMeasure ℱ μ T]
      fun _ ↦ if i = k then 1 else 0) (i k : I) (a b : ℝ≥0) :
    ∀ᵐ ω ∂μ, ∀ t,
      rowCovPath (cutRow T a (f i)) (cutRow T b (f k)) t ω =
        (min (min t (min a b)) T : ℝ≥0) * if i = k then 1 else 0 := by
  filter_upwards [cut_cross_cov_path (f i) (f k) a b,
    constant_cross_path (f i) (f k) _ (hc i k)] with ω hcut hconst t
  rw [hcut t, hconst]

end
end MindFormal.A699Shared
