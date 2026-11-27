import MindFormal.Tools.GroupsWorld.FinitePathIto
import MindFormal.Tools.GroupsWorld.FiniteLimits
import MindFormal.Tools.GroupsWorld.WeightedSemimartingale
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! The weighted Hessian and total square-increment limits for finite
states driven by countably many original common-filtration sources. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open ItoFiltration StochasticCalculus
open MathFin.ItoIntegralL2 (timeMeasure)

theorem boundedVariationOn_const_real {D : Type*} [LinearOrder D] (c : ℝ) (S : Set D) :
    BoundedVariationOn (fun _ : D ↦ c) S := by
  change eVariationOn _ _ ≠ ⊤
  have hz : eVariationOn (fun _ : D ↦ c) S = 0 :=
    (eVariationOn.eq_zero_iff (fun _ : D ↦ c) (s := S)).mpr (fun _ _ _ _ ↦ edist_self c)
  rw [hz]
  exact ENNReal.zero_ne_top

variable {Ω I J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] [Fintype I] [DecidableEq I] [Countable J]
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}

omit [DecidableEq I] in
theorem finiteSquareSum_tendsto (hB : BrownianFiltration μ ℱ B)
    (T : ℝ≥0) (f : I → OriginalRow ℱ μ T J)
    (c : Ω → I → ℝ) (A : I → ℝ≥0 → Ω → ℝ) (X : ℝ≥0 → Ω → I → ℝ)
    (hX : ∀ᵐ ω ∂μ, ∀ s i, X s ω i = c ω i + A i s ω + rowCont hB T (f i) s ω)
    (hc : Measurable c) (hA : ∀ i s, Measurable (A i s))
    (hAc : ∀ i, ∀ᵐ ω ∂μ, ContinuousOn (fun s ↦ A i s ω) (Icc 0 T))
    (hAv : ∀ i, ∀ᵐ ω ∂μ, BoundedVariationOn (fun s ↦ A i s ω) (Icc 0 T)) :
    TendstoInMeasure μ (fun n ω ↦ finiteSquareSum (fun s ↦ X s ω) T (n + 1))
      atTop (fun ω ↦ ∑ i, rowEnergyPath (f i) T ω) := by
  let D : I → ℝ≥0 → Ω → ℝ := fun i s ω ↦ c ω i + A i s ω
  have hDc (i : I) : ∀ᵐ ω ∂μ, ContinuousOn (fun s ↦ D i s ω) (Icc 0 T) := by
    filter_upwards [hAc i] with ω hω
    exact continuousOn_const.add hω
  have hDv (i : I) : ∀ᵐ ω ∂μ, BoundedVariationOn (fun s ↦ D i s ω) (Icc 0 T) := by
    filter_upwards [hAv i] with ω hω
    exact boundedVariationOn_add_real (boundedVariationOn_const_real _ _) hω
  have h := tendstoInMeasure_finsetSum_real Finset.univ fun i _ ↦
    rowCont_add_bv_variation hB T (f i) (D i) T
      (fun s ↦ ((measurable_pi_apply i).comp hc).add (hA i s)) (hDc i) (hDv i)
  apply h.congr_left
  intro n
  filter_upwards [hX] with ω hω
  have heq (i : I) (s : ℝ≥0) : rowCont hB T (f i) s ω + D i s ω = X s ω i := by
    rw [hω s i]
    dsimp only [D]
    ring
  simp only [quadraticVariationApprox, Pi.add_apply, heq, finiteSquareSum,
    uniformPartitionTime_eq_unifPart]
  exact Finset.sum_comm

def finiteCovarianceTerm (F : (I → ℝ) → ℝ) (T : ℝ≥0)
    (f : I → OriginalRow ℱ μ T J) (X : ℝ≥0 → Ω → I → ℝ) (ω : Ω) : ℝ :=
  ∑ i, ∑ j, ∫ s in Ioc 0 T,
    stateSecond F (X s ω) i j * rowCovDensity (f i) (f j) (s, ω) ∂timeMeasure

theorem finiteSecondSum_tendsto (hB : BrownianFiltration μ ℱ B)
    {F : (I → ℝ) → ℝ} (hF : ContDiff ℝ 2 F)
    (T : ℝ≥0) (f : I → OriginalRow ℱ μ T J)
    (c : Ω → I → ℝ) (A : I → ℝ≥0 → Ω → ℝ) (X : ℝ≥0 → Ω → I → ℝ)
    (hX : ∀ᵐ ω ∂μ, ∀ s i, X s ω i = c ω i + A i s ω + rowCont hB T (f i) s ω)
    (hc : Measurable c) (hA : ∀ i s, Measurable (A i s))
    (hAc : ∀ i, ∀ᵐ ω ∂μ, ContinuousOn (fun s ↦ A i s ω) (Icc 0 T))
    (hAv : ∀ i, ∀ᵐ ω ∂μ, BoundedVariationOn (fun s ↦ A i s ω) (Icc 0 T))
    (hXm : ∀ s, AEStronglyMeasurable (X s) μ)
    (hXc : ∀ᵐ ω ∂μ, Continuous fun s ↦ X s ω) :
    TendstoInMeasure μ (fun n ω ↦ finiteSecondSum F (fun s ↦ X s ω) T (n + 1))
      atTop (finiteCovarianceTerm F T f X) := by
  let D : I → ℝ≥0 → Ω → ℝ := fun i s ω ↦ c ω i + A i s ω
  have hDc (i : I) : ∀ᵐ ω ∂μ, ContinuousOn (fun s ↦ D i s ω) (Icc 0 T) := by
    filter_upwards [hAc i] with ω hω
    exact continuousOn_const.add hω
  have hDv (i : I) : ∀ᵐ ω ∂μ, BoundedVariationOn (fun s ↦ D i s ω) (Icc 0 T) := by
    filter_upwards [hAv i] with ω hω
    exact boundedVariationOn_add_real (boundedVariationOn_const_real _ _) hω
  have hw (i j : I) (s : ℝ≥0) :
      AEStronglyMeasurable (fun ω ↦ stateSecond F (X s ω) i j) μ :=
    (stateSecond_continuous hF i j).comp_aestronglyMeasurable (hXm s)
  have hwc (i j : I) : ∀ᵐ ω ∂μ, Continuous fun s ↦ stateSecond F (X s ω) i j := by
    filter_upwards [hXc] with ω hω
    exact (stateSecond_continuous hF i j).comp hω
  have h := tendstoInMeasure_finsetSum_real Finset.univ fun i _ ↦
    tendstoInMeasure_finsetSum_real Finset.univ fun j _ ↦
      rowCont_add_bv_weightedCrossVariation hB T (f i) (f j) (D i) (D j)
        (fun s ω ↦ stateSecond F (X s ω) i j)
        (fun s ↦ (((measurable_pi_apply i).comp hc).add (hA i s)).aestronglyMeasurable)
        (fun s ↦ (((measurable_pi_apply j).comp hc).add (hA j s)).aestronglyMeasurable)
        (hw i j) (hwc i j) (hDc i) (hDv i) (hDc j) (hDv j)
  apply h.congr_left
  intro n
  filter_upwards [hX] with ω hω
  have heq (i : I) (s : ℝ≥0) : rowCont hB T (f i) s ω + D i s ω = X s ω i := by
    rw [hω s i]
    dsimp only [D]
    ring
  simp only [weightedRowCrossSum, Pi.add_apply, heq, finiteSecondSum,
    uniformPartitionTime_eq_unifPart]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset I)) (t := Finset.range (n + 1))]

end
end MindFormal.GroupsWorld
