import MindFormal.Tools.GroupsWorld.WeightedCross
import MindFormal.Tools.GroupsWorld.SemimartingaleVariation
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! Continuous finite-variation perturbations of the original row preserve
all continuously weighted bracket sums. No variation moment or absolute
continuity of the finite-variation term is required. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open ItoFiltration StochasticCalculus
open MathFin.ItoIntegralL2 (timeMeasure)

theorem boundedVariationOn_add_real {D : Type*} [LinearOrder D]
    {a b : D → ℝ} {S : Set D} (ha : BoundedVariationOn a S) (hb : BoundedVariationOn b S) :
    BoundedVariationOn (fun s ↦ a s + b s) S := by
  apply ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ha, hb⟩)
  apply iSup_le
  rintro ⟨n, ⟨u, hu, hs⟩⟩
  calc
    _ ≤ ∑ i ∈ Finset.range n,
        (edist (a (u (i + 1))) (a (u i)) + edist (b (u (i + 1))) (b (u i))) :=
      Finset.sum_le_sum fun _ _ ↦ edist_add_add_le _ _ _ _
    _ = (∑ i ∈ Finset.range n, edist (a (u (i + 1))) (a (u i))) +
        ∑ i ∈ Finset.range n, edist (b (u (i + 1))) (b (u i)) := Finset.sum_add_distrib
    _ ≤ _ := add_le_add (eVariationOn.sum_le hu hs) (eVariationOn.sum_le hu hs)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem weightedRowQuadraticSum_add_bv_error (M A w : ℝ≥0 → Ω → ℝ)
    (T : ℝ≥0) (q : Ω → ℝ)
    (hM : ∀ s, AEStronglyMeasurable (M s) μ)
    (hA : ∀ s, AEStronglyMeasurable (A s) μ)
    (hw : ∀ s, AEStronglyMeasurable (w s) μ)
    (hc : ∀ᵐ ω ∂μ, Continuous fun s ↦ w s ω)
    (hAc : ∀ᵐ ω ∂μ, ContinuousOn (fun s ↦ A s ω) (Icc 0 T))
    (hAv : ∀ᵐ ω ∂μ, BoundedVariationOn (fun s ↦ A s ω) (Icc 0 T))
    (hq : HasQuadraticVariationInProbabilityAt M μ T q) :
    TendstoInMeasure μ (fun n ω ↦ weightedRowQuadraticSum (M + A) w T (n + 1) ω -
      weightedRowQuadraticSum M w T (n + 1) ω) atTop (fun _ ↦ 0) := by
  have hAz : ∀ᵐ ω ∂μ, Tendsto
      (fun n ↦ quadraticVariationApprox A T (n + 1) ω) atTop (𝓝 0) := by
    filter_upwards [hAc, hAv] with ω hcω hvω
    have h := (tendsto_qv_zero_of_continuous_bv T (fun s ↦ A s ω) hcω hvω).comp
      (tendsto_add_atTop_nat 1)
    convert h using 1
    funext n
    rw [quadraticVariationApprox_eq]
    rfl
  have hmod : IsContinuousProcessModification w w μ := ⟨fun _ ↦ .rfl, hc⟩
  have h := generalItoMixedQuadraticApprox_add_sub_tendstoInMeasure_zero
    variationWeightTest variationWeightTest_second_continuous w A M hw hA hM T q hAz hq
    (hmod.uniformPartition_secondDerivative_bounded variationWeightTest
      variationWeightTest_second_continuous T)
  apply h.congr_left
  intro n
  filter_upwards with ω
  simp only [generalItoMixedQuadraticApprox, weightedRowQuadraticSum,
    variationWeightTest_second, Pi.add_apply]
  congr 1 <;> (apply Finset.sum_congr rfl; intro i _; ring)

omit [MeasurableSpace Ω] in
theorem weightedRowCrossSum_polarization (X Y w : ℝ≥0 → Ω → ℝ)
    (T : ℝ≥0) (n : ℕ) (ω : Ω) :
    weightedRowCrossSum X Y w T n ω =
      (weightedRowQuadraticSum (X + Y) w T n ω -
        weightedRowQuadraticSum X w T n ω - weightedRowQuadraticSum Y w T n ω) / 2 := by
  simp only [weightedRowCrossSum, weightedRowQuadraticSum, Pi.add_apply,
    ← Finset.sum_sub_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  ring

variable {J : Type*} [Countable J] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
  {B : J → ℝ≥0 → Ω → ℝ}

theorem rowCont_add_bv_weightedVariation (hB : BrownianFiltration μ ℱ B)
    (T : ℝ≥0) (f : OriginalRow ℱ μ T J) (A w : ℝ≥0 → Ω → ℝ)
    (hA : ∀ s, AEStronglyMeasurable (A s) μ)
    (hw : ∀ s, AEStronglyMeasurable (w s) μ)
    (hc : ∀ᵐ ω ∂μ, Continuous fun s ↦ w s ω)
    (hAc : ∀ᵐ ω ∂μ, ContinuousOn (fun s ↦ A s ω) (Icc 0 T))
    (hAv : ∀ᵐ ω ∂μ, BoundedVariationOn (fun s ↦ A s ω) (Icc 0 T)) :
    TendstoInMeasure μ (fun n ↦ weightedRowQuadraticSum (rowCont hB T f + A) w T (n + 1))
      atTop (fun ω ↦ ∫ s in Ioc 0 T, w s ω * rowEnergyDensity f (s, ω) ∂timeMeasure) := by
  have h := (weightedRowQuadraticSum_add_bv_error (rowCont hB T f) A w T (rowEnergyPath f T)
    (fun s ↦ (rowCont_memLp hB T s f).aestronglyMeasurable) hA hw hc hAc hAv
    (rowCont_quadraticVariation hB T f T)).add_real_noMeas
      (rowCont_weightedVariation hB T f w hw hc)
  apply h.congr
  · intro n
    filter_upwards with ω
    ring
  · filter_upwards with ω
    exact zero_add _

theorem rowCont_add_bv_weightedCrossVariation (hB : BrownianFiltration μ ℱ B)
    (T : ℝ≥0) (f g : OriginalRow ℱ μ T J) (A C w : ℝ≥0 → Ω → ℝ)
    (hA : ∀ s, AEStronglyMeasurable (A s) μ)
    (hC : ∀ s, AEStronglyMeasurable (C s) μ)
    (hw : ∀ s, AEStronglyMeasurable (w s) μ)
    (hc : ∀ᵐ ω ∂μ, Continuous fun s ↦ w s ω)
    (hAc : ∀ᵐ ω ∂μ, ContinuousOn (fun s ↦ A s ω) (Icc 0 T))
    (hAv : ∀ᵐ ω ∂μ, BoundedVariationOn (fun s ↦ A s ω) (Icc 0 T))
    (hCc : ∀ᵐ ω ∂μ, ContinuousOn (fun s ↦ C s ω) (Icc 0 T))
    (hCv : ∀ᵐ ω ∂μ, BoundedVariationOn (fun s ↦ C s ω) (Icc 0 T)) :
    TendstoInMeasure μ (fun n ↦ weightedRowCrossSum (rowCont hB T f + A)
      (rowCont hB T g + C) w T (n + 1)) atTop
      (fun ω ↦ ∫ s in Ioc 0 T, w s ω * rowCovDensity f g (s, ω) ∂timeMeasure) := by
  have hac : ∀ᵐ ω ∂μ, ContinuousOn (fun s ↦ (A + C) s ω) (Icc 0 T) := by
    filter_upwards [hAc, hCc] with ω hω hω'
    exact hω.add hω'
  have hav : ∀ᵐ ω ∂μ, BoundedVariationOn (fun s ↦ (A + C) s ω) (Icc 0 T) := by
    filter_upwards [hAv, hCv] with ω hω hω'
    exact boundedVariationOn_add_real hω hω'
  have h := (((rowCont_add_bv_weightedVariation hB T (f + g) (A + C) w
    (fun s ↦ (hA s).add (hC s)) hw hc hac hav).sub_real_noMeas
      (rowCont_add_bv_weightedVariation hB T f A w hA hw hc hAc hAv)).sub_real_noMeas
        (rowCont_add_bv_weightedVariation hB T g C w hC hw hc hCc hCv)).const_mul_real_noMeas
          (1 / 2 : ℝ)
  apply h.congr
  · intro n
    filter_upwards [rowCont_add hB T f g] with ω hω
    rw [weightedRowCrossSum_polarization]
    have heq : weightedRowQuadraticSum (rowCont hB T (f + g) + (A + C)) w T (n + 1) ω =
        weightedRowQuadraticSum ((rowCont hB T f + A) + (rowCont hB T g + C)) w T (n + 1) ω := by
      simp only [weightedRowQuadraticSum, Pi.add_apply, hω]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [heq]
    ring
  · filter_upwards [integral_weighted_rowCov_polarization T f g w hc] with ω hω
    rw [hω]
    ring

end
end MindFormal.GroupsWorld
