import MindFormal.Tools.GroupsWorld.StoppedVariation
import MindFormal.Tools.GroupsWorld.RowCharacteristics
import StochasticCalculus.WeightedBracketRiemann
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! Continuous weights against the actual countable-row quadratic sums.
Compact path ranges supply the required weight bounds; global derivative
energy assumptions are not added to the loading. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open ItoFiltration StochasticCalculus
open MathFin.ItoIntegralL2 (timeMeasure)

def variationWeightTest (_ x : ℝ) : ℝ := x ^ 3 / 3

theorem variationWeightTest_second (s x : ℝ) :
    itoSpaceSecondDerivative variationWeightTest s x = 2 * x := by
  have hd (y : ℝ) : HasDerivAt (variationWeightTest s) (y ^ 2) y := by
    convert ((hasDerivAt_id y).pow 3).div_const 3 using 1
    · rfl
    · dsimp only [id_eq]
      ring
  unfold itoSpaceSecondDerivative
  simp_rw [funext fun y ↦ (hd y).deriv]
  have hd2 : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
    convert (hasDerivAt_id x).pow 2 using 1
    · rfl
    · simp
  exact hd2.deriv

theorem variationWeightTest_second_continuous :
    Continuous (fun p : ℝ × ℝ ↦ itoSpaceSecondDerivative variationWeightTest p.1 p.2) := by
  simpa only [variationWeightTest_second] using continuous_snd.const_mul (2 : ℝ)

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] [Countable J] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

theorem rowCont_mixedQuadratic_tendsto (hB : BrownianFiltration μ ℱ B)
    (T : ℝ≥0) (f : OriginalRow ℱ μ T J) (Z : ℝ≥0 → Ω → ℝ)
    (hZ : ∀ s, AEStronglyMeasurable (Z s) μ)
    (hc : ∀ᵐ ω ∂μ, Continuous fun s ↦ Z s ω)
    (F : ℝ → ℝ → ℝ)
    (hsecond : Continuous (fun p : ℝ × ℝ ↦ itoSpaceSecondDerivative F p.1 p.2)) :
    TendstoInMeasure μ (fun n ↦ generalItoMixedQuadraticApprox F Z (rowCont hB T f) T (n + 1))
      atTop (fun ω ↦ ∫ s in Ioc 0 T,
        ((1 / 2 : ℝ) * itoSpaceSecondDerivative F s (Z s ω)) * rowEnergyDensity f (s, ω)
          ∂timeMeasure) := by
  have hmod : IsContinuousProcessModification Z Z μ := ⟨fun _ ↦ Filter.EventuallyEq.rfl, hc⟩
  by_cases hT : T = 0
  · subst T
    have hz : TendstoInMeasure μ (fun _ : ℕ ↦ fun _ : Ω ↦ (0 : ℝ)) atTop (fun _ ↦ 0) := by
      intro ε hε
      simpa only [edist_self, not_le.mpr hε, Set.ofPred_false, measure_empty] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ≥0∞)) atTop (𝓝 0))
    apply hz.congr
    · intro n
      filter_upwards with ω
      simp [generalItoMixedQuadraticApprox, uniformPartitionTime]
    · filter_upwards with ω
      simp only [Ioc_self, Measure.restrict_empty, integral_zero_measure]
  have hQmeas (a : ℝ≥0) : AEStronglyMeasurable
      (fun ω ↦ ∫ s in Ioc 0 a, rowVarianceAmplitude f s ω ^ 2 ∂timeMeasure) μ := by
    simp_rw [integral_rowVarianceAmplitude_sq]
    exact ((rowEnergyPath_adapted f a).measurable.mono (ℱ.le a) le_rfl).aestronglyMeasurable
  have hG := bracketStep_process_tendstoInMeasure F hsecond Z Z (rowVarianceAmplitude f) hZ hmod T
    hQmeas
    (rowVarianceAmplitude_sq_integrable f T)
  have hlim := generalItoMixedQuadratic_tendstoInMeasure_of_beforeStop F hsecond
    Z (rowCont hB T f) hZ
    (fun s ↦ (rowCont_memLp hB T s f).aestronglyMeasurable) T (pos_iff_ne_zero.mpr hT)
    (rowEnergyPath f) _
    (fun a ha ↦ by
      simpa only [min_eq_right ha] using rowCont_variationBefore hB T f T a ⟨bot_le, ha⟩)
    (by simpa only [show nonnegativeLebesgueMeasure = timeMeasure from rfl,
      integral_rowVarianceAmplitude_sq] using hG) Z hmod
  apply hlim.congr_right
  filter_upwards with ω
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [rowVarianceAmplitude_sq, indicator_of_mem hs]

def weightedRowQuadraticSum (X w : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range n, w (uniformPartitionTime T n i) ω *
    (X (uniformPartitionTime T n (i + 1)) ω - X (uniformPartitionTime T n i) ω) ^ 2

theorem rowCont_weightedVariation (hB : BrownianFiltration μ ℱ B)
    (T : ℝ≥0) (f : OriginalRow ℱ μ T J) (w : ℝ≥0 → Ω → ℝ)
    (hw : ∀ s, AEStronglyMeasurable (w s) μ)
    (hc : ∀ᵐ ω ∂μ, Continuous fun s ↦ w s ω) :
    TendstoInMeasure μ (fun n ↦ weightedRowQuadraticSum (rowCont hB T f) w T (n + 1))
      atTop (fun ω ↦ ∫ s in Ioc 0 T, w s ω * rowEnergyDensity f (s, ω) ∂timeMeasure) := by
  have h := rowCont_mixedQuadratic_tendsto hB T f w hw hc variationWeightTest
    variationWeightTest_second_continuous
  have hhalf (x : ℝ) : (1 / 2 : ℝ) * (2 * x) = x := by ring
  apply h.congr
  · intro n
    filter_upwards with ω
    simp only [weightedRowQuadraticSum, generalItoMixedQuadraticApprox,
      variationWeightTest_second, hhalf]
  · filter_upwards with ω
    simp only [variationWeightTest_second, hhalf]

end
end MindFormal.GroupsWorld
