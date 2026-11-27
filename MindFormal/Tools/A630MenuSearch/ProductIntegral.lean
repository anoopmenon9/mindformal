import MindFormal.Tools.A630MenuSearch.InputRead
import MindFormal.Tools.GroupsWorld.FiniteStieltjes
import MindFormal.Tools.GroupsWorld.FiniteStateBrackets
import MindFormal.Tools.GroupsWorld.RowVariation
set_option linter.style.header false

namespace MindFormal.A630MenuSearch
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open scoped BigOperators NNReal Topology
open MathFin.QuadraticVariationL2 (unifPart)
open MathFin.ItoIntegralL2 (timeMeasure)
variable {I D : Type*} [Fintype I] [Fintype D]
attribute [local instance] Classical.decEq

theorem product_stieltjes (w x : D → I) (H : ℝ≥0) (X A : ℝ≥0 → I → ℝ)
    (hc : ContinuousOn X (Icc 0 H))
    (hAc : ∀ i, ContinuousOn (fun t ↦ A t i) (Icc 0 H))
    (hAv : ∀ i, BoundedVariationOn (fun t ↦ A t i) (Icc 0 H)) :
    finiteStieltjes (coordinateProduct w x) X A H =
      ∑ d, (StieltjesParts.localIntegral H (fun t ↦ A t (x d)) (fun t ↦ X t (w d))+
        StieltjesParts.localIntegral H (fun t ↦ A t (w d)) (fun t ↦ X t (x d))) := by
  have hp := finiteFirstSum_tendsto_stieltjes (coordinateProduct_smooth w x) H X A hc hAc hAv
  have hx (i : I) : ContinuousOn (fun t ↦ X t i) (Icc 0 H) :=
    (continuous_apply i).comp_continuousOn hc
  have hq := tendsto_finsetSum Finset.univ fun d _ ↦
    (OwnNoiseToolkit.tendsto_left_sums_integral_local H (fun t ↦ A t (x d))
      (fun t ↦ X t (w d)) (hAv _) (hAc _) (hx _)).add
    (OwnNoiseToolkit.tendsto_left_sums_integral_local H (fun t ↦ A t (w d))
      (fun t ↦ X t (x d)) (hAv _) (hAc _) (hx _))
  apply tendsto_nhds_unique hp
  convert hq using 1
  funext n
  simp only [finiteFirstSum, ← Finset.sum_add_distrib]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [← stateFirst_expansion, coordinateProduct_first]

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] [Countable J] {ℱ : Filtration ℝ≥0 mΩ}

omit [IsProbabilityMeasure μ] [Countable J] in
theorem product_covariance (w x : D → I) (H : ℝ≥0)
    (f : I → OriginalRow ℱ μ H J) (X : ℝ≥0 → Ω → I → ℝ) (ω : Ω) :
    finiteCovarianceTerm (coordinateProduct w x) H f X ω =
      2*∑ d, rowCovPath (f (w d)) (f (x d)) H ω := by
  have he a b : (∫ t in Ioc 0 H,
      stateSecond (coordinateProduct w x) (X t ω) a b*
        rowCovDensity (f a) (f b) (t,ω) ∂timeMeasure) =
      stateSecond (coordinateProduct w x) 0 a b * rowCovPath (f a) (f b) H ω := by
    have hh t : stateSecond (coordinateProduct w x) (X t ω) a b =
        stateSecond (coordinateProduct w x) 0 a b := by
      simp only [stateSecond, coordinateProduct_second]
    simp_rw [hh]
    rw [integral_const_mul]
    simp only [rowCovPath, driftPath, min_self]
  unfold finiteCovarianceTerm
  simp_rw [he]
  rw [coordinateProduct_contraction]
  simp_rw [rowCovPath_symm (f (x _)) (f (w _))]
  simp only [← two_mul, Finset.mul_sum]

end
end MindFormal.A630MenuSearch
