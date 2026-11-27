import MindFormal.Tools.ItoMultiplication
import MathFin.Foundations.ItoIntegralRiemannBridge
import MathFin.Foundations.StochasticIntegralCharacterisation
set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
Weighted Riemann sums for the common-filtration integral. The deterministic partition estimates
are those of `MathFin.ItoIntegralRiemannBridge` (Coelho, Apache-2.0; `vendor/NOTICE`). The integral
and multiplier identities here use `BrownianFiltration`, so weights and integrands may read all
the sources. No continuity of the integrand is required.
-/

namespace MindFormal.ItoFiltration
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open MathFin.QuadraticVariationL2 MathFin.ItoIntegralRiemannBridge
open MathFin.ItoIntegralBrownian
open MathFin.StochasticIntegralCharacterisation
open scoped NNReal ENNReal

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}

/-- A predictable property true at every time on almost every path holds for the predictable
product measure, without requiring the filtration to be complete. -/
theorem ae_predMeasure_of_ae_forall [SFinite μ] (T : ℝ≥0) {q : ℝ≥0 × Ω → Prop}
    (hq : MeasurableSet[ℱ.predictable] {z | q z}) (h : ∀ᵐ ω ∂μ, ∀ t, q (t, ω)) :
    ∀ᵐ z ∂predMeasure ℱ μ T, q z := by
  apply ae_iff.mpr
  unfold predMeasure
  rw [trim_measurableSet_eq _
    (show MeasurableSet[ℱ.predictable] {z | ¬ q z} from hq.compl)]
  refine measure_mono_null (t := Set.univ ×ˢ {ω | ¬ ∀ t, q (t, ω)})
    (fun z hz ↦ ⟨Set.mem_univ _, fun hall ↦ hz (hall z.1)⟩) ?_
  rw [Measure.prod_prod, ae_iff.mp h, mul_zero]

/-- Left-endpoint approximation on the uniform partition of `[0,T]`. -/
def stepWeight (T : ℝ≥0) (w : ℝ≥0 → Ω → ℝ) (n : ℕ) : ℝ≥0 × Ω → ℝ :=
  fun z ↦ ∑ k ∈ Finset.range n,
    bandWeight (unifPart T n k) (unifPart T n (k + 1)) (w (unifPart T n k)) z

theorem measurable_stepWeight (T : ℝ≥0) {w : ℝ≥0 → Ω → ℝ}
    (hw : StronglyAdapted ℱ w) (n : ℕ) : Measurable[ℱ.predictable] (stepWeight T w n) := by
  apply Finset.measurable_sum
  intro k _
  exact measurable_bandWeight (unifPart_mono T n (Nat.le_succ k)) (hw _).measurable

omit mΩ in
theorem abs_stepWeight_le (T : ℝ≥0) {w : ℝ≥0 → Ω → ℝ} {C : ℝ}
    (hC : ∀ t ω, |w t ω| ≤ C) (n : ℕ) (z : ℝ≥0 × Ω) : |stepWeight T w n z| ≤ C := by
  have hC0 : 0 ≤ C := (abs_nonneg (w 0 z.2)).trans (hC 0 z.2)
  by_cases hz : z.1 ∈ Set.Ioc 0 T
  · exact abs_sum_indicator_unifPart_le T n hz hC0 (fun t ↦ hC t z.2)
  · have heq : stepWeight T w n z = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      apply Set.indicator_of_notMem
      intro hmem
      exact hz ⟨bot_le.trans_lt hmem.1,
        hmem.2.trans (unifPart_le_T (Finset.mem_range.mp hk))⟩
    simpa [heq] using hC0

omit mΩ in
theorem tendsto_stepWeight (T : ℝ≥0) {w : ℝ≥0 → Ω → ℝ} {z : ℝ≥0 × Ω}
    (hz : z.1 ∈ Set.Ioc 0 T) (hw : ContinuousOn (fun t ↦ w t z.2) (Set.Icc 0 T)) :
    Tendsto (fun n ↦ stepWeight T w n z) atTop (𝓝 (w z.1 z.2)) :=
  tendsto_sum_indicator_unifPart T hz (hw _ ⟨hz.1.le, hz.2⟩)

/-- Multiplication by a bounded predictable process on the ground-filtration integrand space. -/
def mulWeight (T : ℝ≥0) (w : ℝ≥0 → Ω → ℝ) (hw : IsStronglyPredictable ℱ w)
    {C : ℝ} (hC : ∀ t ω, |w t ω| ≤ C) :
    Lp ℝ 2 (predMeasure ℱ μ T) →L[ℝ] Lp ℝ 2 (predMeasure ℱ μ T) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  exact boundedMulCLM (Function.uncurry w) hw.aestronglyMeasurable C
    (Eventually.of_forall fun z ↦ (Real.norm_eq_abs _).trans_le (hC z.1 z.2))

theorem coeFn_mulWeight (T : ℝ≥0) (w : ℝ≥0 → Ω → ℝ) (hw : IsStronglyPredictable ℱ w)
    {C : ℝ} (hC : ∀ t ω, |w t ω| ≤ C) (f : Lp ℝ 2 (predMeasure ℱ μ T)) :
    ⇑(mulWeight T w hw hC f) =ᵐ[predMeasure ℱ μ T] fun z ↦ w z.1 z.2 * f z := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  exact coeFn_boundedMulCLM (Function.uncurry w) hw.aestronglyMeasurable C
    (Eventually.of_forall fun z ↦ (Real.norm_eq_abs _).trans_le (hC z.1 z.2)) f

/-- The left-endpoint multiplier, as a sum of bounded adapted interval multipliers. -/
def stepMul (T : ℝ≥0) (w : ℝ≥0 → Ω → ℝ) (hw : StronglyAdapted ℱ w)
    {C : ℝ} (hC : ∀ t ω, |w t ω| ≤ C) (n : ℕ) :
    Lp ℝ 2 (predMeasure ℱ μ T) →L[ℝ] Lp ℝ 2 (predMeasure ℱ μ T) :=
  ∑ k ∈ Finset.range n, mulBand T (unifPart_mono T n (Nat.le_succ k))
    (w (unifPart T n k)) (hw _).measurable (hC _)

theorem coeFn_stepMul (T : ℝ≥0) (w : ℝ≥0 → Ω → ℝ) (hw : StronglyAdapted ℱ w)
    {C : ℝ} (hC : ∀ t ω, |w t ω| ≤ C) (n : ℕ) (f : Lp ℝ 2 (predMeasure ℱ μ T)) :
    ⇑(stepMul T w hw hC n f) =ᵐ[predMeasure ℱ μ T] fun z ↦ stepWeight T w n z * f z := by
  classical
  simp only [stepMul, sum_apply]
  refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
  filter_upwards [(eventually_all_finset _).mpr fun k _ ↦ coeFn_mulBand T
    (unifPart_mono T n (Nat.le_succ k)) (w (unifPart T n k)) (hw _).measurable (hC _) f]
    with z hz
  simp only [stepWeight, Finset.sum_mul]
  exact Finset.sum_congr rfl hz

/-- **Convergence of the weighted integrands** for a bounded predictable weight with almost
surely continuous paths and an arbitrary predictable `L²` integrand. -/
theorem tendsto_stepMul [IsFiniteMeasure μ] (T : ℝ≥0) (w : ℝ≥0 → Ω → ℝ)
    (hw : IsStronglyPredictable ℱ w) {C : ℝ} (hC : ∀ t ω, |w t ω| ≤ C)
    (hc : ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ w t ω) (Set.Icc 0 T))
    (f : Lp ℝ 2 (predMeasure ℱ μ T)) :
    Tendsto (fun n ↦ stepMul T w hw.stronglyAdapted hC n f) atTop
      (𝓝 (mulWeight T w hw hC f)) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  have hsupp : ∀ᵐ z ∂predMeasure ℱ μ T, z ∈ Set.Ioc 0 T ×ˢ (Set.univ : Set Ω) := by
    rw [predMeasure_eq_restrict]
    exact ae_restrict_mem (measurableSet_predictable_Ioc_prod (𝓕 := ℱ) 0 T MeasurableSet.univ)
  have hconv : ∀ᵐ z ∂predMeasure ℱ μ T,
      Tendsto (fun n ↦ stepWeight T w n z) atTop (𝓝 (w z.1 z.2)) := by
    have hm : MeasurableSet[ℱ.predictable] {z : ℝ≥0 × Ω | z.1 ∈ Set.Ioc 0 T →
        Tendsto (fun n ↦ stepWeight T w n z) atTop (𝓝 (w z.1 z.2))} := by
      have hs : MeasurableSet[ℱ.predictable] {z : ℝ≥0 × Ω | z.1 ∈ Set.Ioc 0 T} := by
        convert measurableSet_predictable_Ioc_prod (𝓕 := ℱ) 0 T MeasurableSet.univ using 1
        ext z
        simp
      exact hs.himp (measurableSet_tendsto_fun (l := atTop)
        (fun n ↦ measurable_stepWeight T hw.stronglyAdapted n) hw.measurable)
    filter_upwards [ae_predMeasure_of_ae_forall T hm
      (hc.mono fun ω hω t ht ↦ tendsto_stepWeight T ht hω), hsupp] with z hz hzT
    exact hz hzT.1
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mpr
  have hbound : MemLp (fun z ↦ C * ‖f z‖) 2 (predMeasure ℱ μ T) :=
    (Lp.memLp f).norm.const_mul C
  refine MathFin.tendsto_eLpNorm_sub_of_dominated_convergence
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (fun z ↦ C * ‖f z‖)
    (fun n ↦ (Lp.aestronglyMeasurable (stepMul T w hw.stronglyAdapted hC n f))) hbound
    (fun n ↦ ?_) ?_
  · filter_upwards [coeFn_stepMul T w hw.stronglyAdapted hC n f] with z hz
    rw [hz, norm_mul]
    exact mul_le_mul_of_nonneg_right
      ((Real.norm_eq_abs _).trans_le (abs_stepWeight_le T hC n z)) (norm_nonneg _)
  · filter_upwards [hconv, ae_all_iff.mpr (fun n ↦ coeFn_stepMul T w hw.stronglyAdapted hC n f),
      coeFn_mulWeight T w hw hC f] with z hz hs hg
    simp_rw [hs, hg]
    exact hz.mul_const (f z)

/-- The stochastic sum read from the continuous integral path. -/
def riemannSum [IsFiniteMeasure μ] (B : J → ℝ≥0 → Ω → ℝ) (j : J) (T : ℝ≥0)
    (w : ℝ≥0 → Ω → ℝ) (f : Lp ℝ 2 (predMeasure ℱ μ T)) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range n, w (unifPart T n k) ω *
    (itoCont B j T f (unifPart T n (k + 1)) ω - itoCont B j T f (unifPart T n k) ω)

/-- The integral of the step multiplier is its Riemann sum, almost surely. -/
theorem itoAt_stepMul [IsProbabilityMeasure μ] (hB : BrownianFiltration μ ℱ B) (j : J)
    (T : ℝ≥0) (w : ℝ≥0 → Ω → ℝ) (hw : StronglyAdapted ℱ w) {C : ℝ}
    (hC : ∀ t ω, |w t ω| ≤ C) (f : Lp ℝ 2 (predMeasure ℱ μ T)) (n : ℕ) :
    ⇑(itoAt hB j T T (stepMul T w hw hC n f)) =ᵐ[μ] riemannSum B j T w f n := by
  classical
  have hterm (k : ℕ) (hk : k ∈ Finset.range n) :
      ⇑(itoAt hB j T T (mulBand T (unifPart_mono T n (Nat.le_succ k))
        (w (unifPart T n k)) (hw _).measurable (hC _) f)) =ᵐ[μ] fun ω ↦
        w (unifPart T n k) ω * (itoCont B j T f (unifPart T n (k + 1)) ω -
          itoCont B j T f (unifPart T n k) ω) := by
    have hkT : unifPart T n k ≤ T := unifPart_le_T (Finset.mem_range.mp hk).le
    have hk1T : unifPart T n (k + 1) ≤ T := unifPart_le_T (Finset.mem_range.mp hk)
    have hi := coeFn_itoAt_mulBand hB j T T (unifPart_mono T n (Nat.le_succ k))
      (w (unifPart T n k)) (hw _).measurable (hC _) f
    have h0 := itoCont_version hB j T f (unifPart T n k)
    have h1 := itoCont_version hB j T f (unifPart T n (k + 1))
    rw [min_eq_left hkT] at h0
    rw [min_eq_left hk1T] at h1
    rw [min_eq_right hkT, min_eq_right hk1T] at hi
    filter_upwards [hi, h0, h1] with ω hω h0ω h1ω
    rw [hω, h0ω, h1ω]
  simp only [stepMul, sum_apply, map_sum]
  refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
  filter_upwards [(eventually_all_finset _).mpr hterm] with ω hω
  exact Finset.sum_congr rfl hω

/-- **Weighted stochastic Riemann sums converge in probability to the weighted integral.**
The integral and both processes use the common filtration; the loading is any predictable
`L²` class. -/
theorem tendstoInMeasure_riemannSum [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B) (j : J) (T : ℝ≥0) (w : ℝ≥0 → Ω → ℝ)
    (hw : IsStronglyPredictable ℱ w) {C : ℝ} (hC : ∀ t ω, |w t ω| ≤ C)
    (hc : ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ w t ω) (Set.Icc 0 T))
    (f : Lp ℝ 2 (predMeasure ℱ μ T)) :
    TendstoInMeasure μ (riemannSum B j T w f) atTop (itoAt hB j T T (mulWeight T w hw hC f)) := by
  have hLp := ((itoAt hB j T T).continuous.tendsto _).comp (tendsto_stepMul T w hw hC hc f)
  have hm := tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hLp)
  exact hm.congr (fun n ↦ itoAt_stepMul hB j T w hw.stronglyAdapted hC f n) (EventuallyEq.refl _ _)

theorem aestronglyMeasurable_riemannSum [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B) (j : J) (T : ℝ≥0) (w : ℝ≥0 → Ω → ℝ)
    (hw : StronglyAdapted ℱ w) {C : ℝ} (hC : ∀ t ω, |w t ω| ≤ C)
    (f : Lp ℝ 2 (predMeasure ℱ μ T)) (n : ℕ) :
    AEStronglyMeasurable (riemannSum B j T w f n) μ :=
  (Lp.aestronglyMeasurable _).congr (itoAt_stepMul hB j T w hw hC f n)

/-- Hold a weight constant after the horizon. -/
def clampWeight (T : ℝ≥0) (w : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  fun t ω ↦ w (min t T) ω

theorem predictable_clampWeight (T : ℝ≥0) (w : ℝ≥0 → Ω → ℝ)
    (hw : IsStronglyPredictable ℱ w) : IsStronglyPredictable ℱ (clampWeight T w) := by
  have hs := (measurableSet_predictable_Ioi_prod (𝓕 := ℱ) (i := T)
    (s := (Set.univ : Set Ω)) MeasurableSet.univ).compl
  have hm := (hw.measurable.indicator hs).add
    (measurable_afterWeight (hw.stronglyAdapted T).measurable)
  have heq : Function.uncurry (clampWeight T w) =
      (Set.Ioi T ×ˢ (Set.univ : Set Ω))ᶜ.indicator (Function.uncurry w) +
        afterWeight T (w T) := by
    funext z
    by_cases hz : z.1 ≤ T
    · simp [Function.uncurry, clampWeight, min_eq_left hz, afterWeight, not_lt.mpr hz]
    · simp [Function.uncurry, clampWeight, min_eq_right (not_le.mp hz).le,
        afterWeight, not_le.mp hz]
  change StronglyMeasurable[ℱ.predictable] (Function.uncurry (clampWeight T w))
  rw [heq]
  exact hm.stronglyMeasurable

omit mΩ in
theorem abs_clampWeight_le (T : ℝ≥0) (w : ℝ≥0 → Ω → ℝ) {C : ℝ}
    (hC : ∀ t ∈ Set.Icc 0 T, ∀ ω, |w t ω| ≤ C) :
    ∀ t ω, |clampWeight T w t ω| ≤ C := fun t ω ↦ hC (min t T) ⟨bot_le, min_le_right _ _⟩ ω

/-- Multiply by a weight bounded only on the working horizon. -/
def mulWeightOn (T : ℝ≥0) (w : ℝ≥0 → Ω → ℝ) (hw : IsStronglyPredictable ℱ w)
    {C : ℝ} (hC : ∀ t ∈ Set.Icc 0 T, ∀ ω, |w t ω| ≤ C) :
    Lp ℝ 2 (predMeasure ℱ μ T) →L[ℝ] Lp ℝ 2 (predMeasure ℱ μ T) :=
  mulWeight T (clampWeight T w) (predictable_clampWeight T w hw) (abs_clampWeight_le T w hC)

theorem coeFn_mulWeightOn [SFinite μ] (T : ℝ≥0) (w : ℝ≥0 → Ω → ℝ)
    (hw : IsStronglyPredictable ℱ w) {C : ℝ}
    (hC : ∀ t ∈ Set.Icc 0 T, ∀ ω, |w t ω| ≤ C) (f : Lp ℝ 2 (predMeasure ℱ μ T)) :
    ⇑(mulWeightOn T w hw hC f) =ᵐ[predMeasure ℱ μ T] fun z ↦ w z.1 z.2 * f z := by
  have hsupp : ∀ᵐ z ∂predMeasure ℱ μ T, z ∈ Set.Ioc 0 T ×ˢ (Set.univ : Set Ω) := by
    rw [predMeasure_eq_restrict]
    exact ae_restrict_mem (measurableSet_predictable_Ioc_prod (𝓕 := ℱ) 0 T MeasurableSet.univ)
  filter_upwards [coeFn_mulWeight T (clampWeight T w) (predictable_clampWeight T w hw)
    (abs_clampWeight_le T w hC) f, hsupp] with z hz hs
  rw [mulWeightOn, hz]
  simp only [clampWeight, min_eq_left hs.1.2]

end
end MindFormal.ItoFiltration
