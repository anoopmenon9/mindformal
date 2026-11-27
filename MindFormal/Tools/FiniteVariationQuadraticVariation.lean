import MindFormal.Tools.BrownianQuadraticVariation
import MathFin.Foundations.ItoFormulaAdapted
import Mathlib.Topology.EMetricSpace.BoundedVariation
set_option linter.style.header false

/-!
Continuous finite-variation paths contribute no quadratic variation, including a reflected
run's regulator. No Lipschitz bound in time is imposed on the regulator. Addition of such a
path preserves any quadratic-variation limit in probability along uniform partitions.
-/
namespace MindFormal
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open MathFin.QuadraticVariationL2 MathFin.ItoIntegralBrownian
open BrownianFiltration

/-- The sum of absolute increments is bounded by the actual path variation. -/
theorem sum_abs_increments_le_variation (T : ℝ≥0) (a : ℝ≥0 → ℝ)
    (ha : BoundedVariationOn a (Set.Icc 0 T)) (n : ℕ) :
    (∑ k ∈ Finset.range n, |a (unifPart T n (k + 1)) - a (unifPart T n k)|) ≤
      (eVariationOn a (Set.Icc 0 T)).toReal := by
  rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal ha, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _)]
  simp_rw [← Real.dist_eq, ← edist_dist]
  exact eVariationOn.sum_le_of_monotoneOn_Iic
    (fun i _ j _ hij ↦ unifPart_mono T n hij)
    (fun k hk ↦ ⟨bot_le, unifPart_le_T hk⟩)

/-- A continuous finite-variation path has zero quadratic variation. Only the working
horizon's variation is needed; in particular a floor regulator need not be time-Lipschitz. -/
theorem tendsto_qv_zero_of_continuous_bv (T : ℝ≥0) (a : ℝ≥0 → ℝ)
    (hc : ContinuousOn a (Set.Icc 0 T)) (ha : BoundedVariationOn a (Set.Icc 0 T)) :
    Tendsto (fun n ↦ ∑ k ∈ Finset.range n,
      (a (unifPart T n (k + 1)) - a (unifPart T n k)) ^ 2) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let V := (eVariationOn a (Set.Icc 0 T)).toReal
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hd : 0 < ε / (V + 1) := div_pos hε (by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (MathFin.ItoFormulaAdapted.eventually_abs_sub_unifPart_lt T hc hd)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  calc
    _ ≤ ε / (V + 1) * ∑ k ∈ Finset.range n,
        |a (unifPart T n (k + 1)) - a (unifPart T n k)| := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k hk
      have hk' := (hN n hn k (Finset.mem_range.mp hk)).le
      nlinarith [abs_nonneg (a (unifPart T n (k + 1)) - a (unifPart T n k)),
        sq_abs (a (unifPart T n (k + 1)) - a (unifPart T n k))]
    _ ≤ ε / (V + 1) * V := mul_le_mul_of_nonneg_left
      (sum_abs_increments_le_variation T a ha n) hd.le
    _ < ε := by
      have h := (div_mul_cancel₀ ε (by linarith : V + 1 ≠ 0))
      nlinarith

/-- Pathwise Cauchy--Schwarz for the discrete covariation. -/
theorem abs_covariationSum_le {Ω : Type*} (X Y : ℝ≥0 → Ω → ℝ)
    (T : ℝ≥0) (n : ℕ) (ω : Ω) :
    |covariationSum X Y T n ω| ≤
      Real.sqrt (quadraticSum X T n ω) * Real.sqrt (quadraticSum Y T n ω) := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simpa only [abs_mul, sq_abs, quadraticSum] using Real.sum_mul_le_sqrt_mul_sqrt (Finset.range n)
    (fun k ↦ |X (unifPart T n (k + 1)) ω - X (unifPart T n k) ω|)
    (fun k ↦ |Y (unifPart T n (k + 1)) ω - Y (unifPart T n k) ω|)

/-- A continuous finite-variation perturbation preserves the quadratic variation in
probability. The variation bound is path-dependent; no moments of that bound are assumed. -/
theorem tendstoInMeasure_qv_add_bv {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (X A : ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (hX : ∀ t, Measurable (X t)) (hA : ∀ t, Measurable (A t)) {v : Ω → ℝ}
    (hc : ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ A t ω) (Set.Icc 0 T))
    (hb : ∀ᵐ ω ∂μ, BoundedVariationOn (fun t ↦ A t ω) (Set.Icc 0 T))
    (hq : TendstoInMeasure μ (quadraticSum X T) atTop v) :
    TendstoInMeasure μ (quadraticSum (X + A) T) atTop v := by
  have hm : ∀ n, AEStronglyMeasurable (quadraticSum (X + A) T n) μ := fun n ↦
    (measurable_quadraticSum (fun t ↦ (hX t).add (hA t)) T n).aestronglyMeasurable
  apply (exists_seq_tendstoInMeasure_atTop_iff hm).mpr
  intro ns hns
  obtain ⟨ks, hks, hlim⟩ := (hq.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨ks, hks, ?_⟩
  filter_upwards [hlim, hc, hb] with ω hω hcω hbω
  have ha := (tendsto_qv_zero_of_continuous_bv T (fun t ↦ A t ω) hcω hbω).comp
    (hns.comp hks).tendsto_atTop
  have hbound := hω.sqrt.mul ha.sqrt
  simp only [Real.sqrt_zero, mul_zero] at hbound
  have hcross : Tendsto (fun n ↦ covariationSum X A T (ns (ks n)) ω) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n ↦ ?_) hbound
    exact abs_covariationSum_le X A T _ ω
  have htotal := (hω.add ha).add (hcross.const_mul 2)
  simp only [add_zero, mul_zero] at htotal
  convert htotal using 1
  funext n
  change quadraticSum (X + A) T (ns (ks n)) ω =
    quadraticSum X T (ns (ks n)) ω + quadraticSum A T (ns (ks n)) ω +
      2 * covariationSum X A T (ns (ks n)) ω
  have hp := covariationSum_polarization X A T (ns (ks n)) ω
  linarith

end
end MindFormal
