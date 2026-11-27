import MindFormal.Tools.GroupsWorld.IndependentBrownianGrid
set_option linter.style.header false

/-! Actual convergence in probability of stopped cross sums for distinct
original Brownian coordinates. No natural-filtration reduction is used. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
open StochasticCalculus

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {B C : ℝ≥0 → Ω → ℝ}

def clampedGrid (T a : ℝ≥0) (n i : ℕ) : ℝ≥0 :=
  min (uniformPartitionTime T n i) a

theorem clampedGrid_mono (T a : ℝ≥0) (n : ℕ) : Monotone (clampedGrid T a n) :=
  fun _ _ hij ↦ min_le_min (monotone_uniformPartitionTime T n hij) le_rfl

theorem clampedGrid_zero (T a : ℝ≥0) (n : ℕ) : clampedGrid T a n 0 = 0 := by
  simp only [clampedGrid, uniformPartitionTime, Nat.cast_zero, mul_zero, zero_div]
  exact min_eq_left bot_le

theorem clampedGrid_top (T a : ℝ≥0) {n : ℕ} (hn : 0 < n) :
    clampedGrid T a n n = min T a := by
  have hn0 : (n : ℝ≥0) ≠ 0 := by exact_mod_cast hn.ne'
  rw [clampedGrid, uniformPartitionTime, mul_div_cancel_right₀ _ hn0]

theorem clampedGrid_width_le (T a : ℝ≥0) {n : ℕ} (hn : 0 < n) (i : ℕ) :
    (clampedGrid T a n (i + 1) : ℝ) - clampedGrid T a n i ≤
      ((T / (n : ℝ≥0) : ℝ≥0) : ℝ) := by
  have hmono : (clampedGrid T a n i : ℝ) ≤ clampedGrid T a n (i + 1) := by
    exact_mod_cast clampedGrid_mono T a n (Nat.le_succ i)
  have hmin := abs_min_sub_min_le_max
    (uniformPartitionTime T n (i + 1) : ℝ) (a : ℝ)
    (uniformPartitionTime T n i : ℝ) (a : ℝ)
  have hraw : |(clampedGrid T a n (i + 1) : ℝ) - clampedGrid T a n i| ≤
      |(uniformPartitionTime T n (i + 1) : ℝ) - uniformPartitionTime T n i| := by
    simpa only [clampedGrid, NNReal.coe_min, sub_self, abs_zero,
      max_eq_left (abs_nonneg ((uniformPartitionTime T n (i + 1) : ℝ) -
        uniformPartitionTime T n i))] using hmin
  rw [abs_of_nonneg (sub_nonneg.mpr hmono)] at hraw
  exact hraw.trans_eq (by
    simpa only [NNReal.dist_eq] using dist_uniformPartitionTime_succ_eq T hn i)

theorem independent_stopped_brownian_cross_meanSquare
    (hB : IsPreBrownianReal B μ) (hC : IsPreBrownianReal C μ)
    (hBm : ∀ t, Measurable (B t)) (hCm : ∀ t, Measurable (C t))
    (hind : IndepFun (fun ω t ↦ B t ω) (fun ω t ↦ C t ω) μ)
    (b c T : ℝ≥0) {n : ℕ} (hn : 0 < n) :
    (∫ ω, (quadraticCovariationApprox
      (fun t ω ↦ B (min t b) ω) (fun t ω ↦ C (min t c) ω) T n ω) ^ 2 ∂μ) ≤
      ((T / (n : ℝ≥0) : ℝ≥0) : ℝ) * (min T c : ℝ≥0) := by
  change (∫ ω, (∑ i ∈ Finset.range n,
    (B (clampedGrid T b n (i + 1)) ω - B (clampedGrid T b n i) ω) *
    (C (clampedGrid T c n (i + 1)) ω - C (clampedGrid T c n i) ω)) ^ 2 ∂μ) ≤ _
  rw [independent_brownian_grid_cross_moment hB hC hBm hCm hind
    _ _ (clampedGrid_mono T b n) (clampedGrid_mono T c n)]
  calc
    _ ≤ ∑ i ∈ Finset.range n, ((T / (n : ℝ≥0) : ℝ≥0) : ℝ) *
        ((clampedGrid T c n (i + 1) : ℝ) - clampedGrid T c n i) := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_right (clampedGrid_width_le T b hn i)
      exact sub_nonneg.mpr (by exact_mod_cast clampedGrid_mono T c n (Nat.le_succ i))
    _ = _ := by
      rw [← Finset.mul_sum,
        Finset.sum_range_sub (fun i ↦ (clampedGrid T c n i : ℝ)) n, clampedGrid_top T c hn,
        clampedGrid_zero, NNReal.coe_zero, sub_zero]

theorem inMeasure_of_meanSquare
    {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hm : ∀ n, MemLp (fun ω ↦ f n ω - g ω) 2 μ)
    (h : Tendsto (fun n ↦ ∫ ω, (f n ω - g ω) ^ 2 ∂μ) atTop (𝓝 0)) :
    TendstoInMeasure μ f atTop g := by
  apply tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
  have he (n) : eLpNorm (fun ω ↦ f n ω - g ω) 2 μ =
      ENNReal.ofReal (Real.sqrt (∫ ω, (f n ω - g ω) ^ 2 ∂μ)) := by
    rw [(hm n).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
      ENNReal.toReal_ofNat, ← one_div, ← Real.sqrt_eq_rpow]
    congr 2
    exact integral_congr_ae (.of_forall fun ω ↦ by simp [Real.norm_eq_abs])
  have hl := ENNReal.tendsto_ofReal h.sqrt
  change Tendsto (fun n ↦ eLpNorm (fun ω ↦ f n ω - g ω) 2 μ) atTop (𝓝 0)
  simpa only [he, Real.sqrt_zero, ENNReal.ofReal_zero] using hl

theorem independent_stopped_brownian_covariation
    (hB : IsPreBrownianReal B μ) (hC : IsPreBrownianReal C μ)
    (hBm : ∀ t, Measurable (B t)) (hCm : ∀ t, Measurable (C t))
    (hind : IndepFun (fun ω t ↦ B t ω) (fun ω t ↦ C t ω) μ) (b c T : ℝ≥0) :
    TendstoInMeasure μ (fun n ↦ quadraticCovariationApprox
      (fun t ω ↦ B (min t b) ω) (fun t ω ↦ C (min t c) ω) T (n + 1))
        atTop (fun _ ↦ 0) := by
  apply inMeasure_of_meanSquare
  · intro n
    simp only [sub_zero]
    apply memLp_finsetSum
    intro i _
    exact brownian_increment_product_memLp hB hC _ _ _ _
  · simp only [sub_zero]
    have hmesh : Tendsto
        (fun n : ℕ ↦ ((T / ((n + 1 : ℕ) : ℝ≥0) : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
      simpa only [NNReal.coe_div, NNReal.coe_natCast] using
        (Filter.tendsto_add_atTop_iff_nat 1).2 (tendsto_const_div_atTop_nhds_zero_nat (T : ℝ))
    apply squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (fun n ↦ independent_stopped_brownian_cross_meanSquare hB hC hBm hCm hind b c T
        (Nat.zero_lt_succ n))
    simpa only [zero_mul] using hmesh.mul_const ((min T c : ℝ≥0) : ℝ)

end
end MindFormal.GroupsWorld
