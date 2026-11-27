import MindFormal.Tools.GroupsWorld.ContinuousRow
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-!
One simultaneous continuous version of an original square-summable loading
row, obtained as an almost surely uniform limit of original finite sums.
-/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal InnerProductSpace Topology
open ItoFiltration

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

theorem rowApprox_ae_eventually_small (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f : OriginalRow ℱ μ T J) :
    ∀ᵐ ω ∂μ, (∀ n, Continuous fun t ↦ rowApprox hB T f n t ω) ∧
      ∃ N, ∀ n ≥ N, ∀ t ≤ T,
        |rowApprox hB T f n t ω - rowApprox hB T f (n + 1) t ω|
          ≤ (1 / 2 : ℝ) ^ n := by
  let A : ℕ → Set Ω := fun n ↦ {ω | ∃ t ≤ T, (1 / 2 : ℝ) ^ n
    < |rowApprox hB T f n t ω - rowApprox hB T f (n + 1) t ω|}
  have hconv : (∑' n, μ (A n)) ≠ ∞ := by
    have heq : ∀ n, μ (A n) = ENNReal.ofReal (μ.real (A n)) :=
      fun _ ↦ (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
    simp_rw [heq]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg)
      (rowApprox_summable_excursion hB T f)]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_all_iff.mpr (rowApprox_continuous hB T f),
    ae_eventually_notMem hconv] with ω hc hω
  refine ⟨hc, ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hω
  refine ⟨N, fun n hn t ht ↦ ?_⟩
  have hs := hN n hn
  simp only [A, Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hs
  exact hs t ht

/-- The measurable pointwise limit of the original finite approximations. -/
def rowLimitPath (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f : OriginalRow ℱ μ T J) (t : ℝ≥0) (ω : Ω) : ℝ :=
  limUnder atTop fun n ↦ rowApprox hB T f n t ω

/-- The original row process, frozen after its defining horizon. -/
def rowCont (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f : OriginalRow ℱ μ T J) (t : ℝ≥0) : Ω → ℝ :=
  rowLimitPath hB T f (min t T)

theorem rowApprox_ae_uniform (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f : OriginalRow ℱ μ T J) :
    ∀ᵐ ω ∂μ, TendstoUniformlyOn (fun n t ↦ rowApprox hB T f n t ω)
        (fun t ↦ rowLimitPath hB T f t ω) atTop (Set.Iic T) ∧
      ContinuousOn (fun t ↦ rowLimitPath hB T f t ω) (Set.Iic T) := by
  filter_upwards [rowApprox_ae_eventually_small hB T f] with ω ⟨hc, N, hN⟩
  let F : ℕ → ℝ≥0 → ℝ := fun n t ↦ rowApprox hB T f n t ω
  have hstep : ∀ t ≤ T, ∀ k, dist (F (k + N) t) (F (k + 1 + N) t)
      ≤ (1 / 2 : ℝ) ^ N * (1 / 2 : ℝ) ^ k := by
    intro t ht k
    rw [show k + 1 + N = (k + N) + 1 by ring, dist_eq_norm, Real.norm_eq_abs]
    refine (hN (k + N) (Nat.le_add_left N k) t ht).trans (le_of_eq ?_)
    rw [pow_add]
    ring
  have htends : ∀ t ≤ T, Tendsto (fun n ↦ F n t) atTop
      (𝓝 (rowLimitPath hB T f t ω)) := by
    intro t ht
    have hshift : CauchySeq fun k ↦ F (k + N) t :=
      cauchySeq_of_le_geometric (1 / 2) ((1 / 2 : ℝ) ^ N) (by norm_num) (hstep t ht)
    exact ((cauchySeq_shift N).mp hshift).tendsto_limUnder
  have hu : TendstoUniformlyOn F (fun t ↦ rowLimitPath hB T f t ω) atTop
      (Set.Iic T) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hz : Tendsto (fun n ↦ 2 * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)).const_mul 2
    filter_upwards [eventually_ge_atTop N, hz.eventually_lt_const hε] with n hn hnε
    intro t ht
    rw [Set.mem_Iic] at ht
    rw [dist_comm]
    have htn := (htends t ht).comp (tendsto_add_atTop_nat n)
    have hs : ∀ k, dist (F (k + n) t) (F (k + n + 1) t)
        ≤ (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ k := by
      intro k
      rw [dist_eq_norm, Real.norm_eq_abs]
      refine (hN (k + n) (hn.trans (Nat.le_add_left n k)) t ht).trans (le_of_eq ?_)
      rw [pow_add]
      ring
    have h0 := dist_le_of_le_geometric_of_tendsto₀ (1 / 2) ((1 / 2 : ℝ) ^ n)
      (by norm_num) (f := fun k ↦ F (k + n) t)
      (fun k ↦ by simpa only [add_right_comm] using hs k) htn
    simp only [zero_add] at h0
    refine lt_of_le_of_lt (h0.trans (le_of_eq ?_)) hnε
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    ring
  refine ⟨hu, hu.continuousOn (Eventually.of_forall fun n ↦ (hc n).continuousOn).frequently⟩

/-- Almost surely the entire selected row path is continuous. -/
theorem rowCont_continuous (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f : OriginalRow ℱ μ T J) :
    ∀ᵐ ω ∂μ, Continuous fun t ↦ rowCont hB T f t ω := by
  filter_upwards [rowApprox_ae_uniform hB T f] with ω ⟨_, hc⟩
  exact hc.comp_continuous (continuous_id.min continuous_const)
    (fun t ↦ Set.mem_Iic.mpr (min_le_right t T))

/-- The limit remains adapted to the original common filtration. -/
theorem rowCont_adapted (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f : OriginalRow ℱ μ T J) : StronglyAdapted ℱ (rowCont hB T f) := by
  intro t
  have hm : ∀ n, StronglyMeasurable[ℱ t]
      (fun ω ↦ rowApprox hB T f n (min t T) ω) := fun n ↦
    ((rowApprox_martingale hB T f n).stronglyAdapted (min t T)).mono
      (ℱ.mono (min_le_left t T))
  let : MeasurableSpace Ω := ℱ t
  exact StronglyMeasurable.limUnder hm

theorem rowCont_zero (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f : OriginalRow ℱ μ T J) (ω : Ω) : rowCont hB T f 0 ω = 0 := by
  simp only [rowCont, rowLimitPath, rowApprox, finiteIntegral,
    min_eq_left (zero_le : (0 : ℝ≥0) ≤ T), itoCont_zero, Finset.sum_const_zero]
  exact tendsto_const_nhds.limUnder_eq

end
end MindFormal.GroupsWorld
