import MindFormal.Tools.GroupsWorld.RowSlices
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-!
Continuous completion of original finite-source sums on a fixed horizon.
Fast finite approximations are chosen in the original Hilbert row space;
no independent Brownian copy or separately chosen time-slice version is used.
-/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal InnerProductSpace Topology
open ItoFiltration

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

theorem exists_fastSources (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f : OriginalRow ℱ μ T J) (n : ℕ) :
    ∃ s : Finset J,
      ‖(∑ j ∈ s, ito hB j T (f j)) - rowIntegral hB T f‖ ≤ (1 / 4 : ℝ) ^ n := by
  have h := (rowIntegral_finiteSums hB T f).eventually
    (Metric.ball_mem_nhds _ (by positivity : (0 : ℝ) < (1 / 4 : ℝ) ^ n))
  obtain ⟨s, hs⟩ := h.exists
  exact ⟨s, by simpa only [Metric.mem_ball, dist_eq_norm] using hs.le⟩

/-- Summably fast finite approximations, selected from the original sums. -/
def fastSources (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f : OriginalRow ℱ μ T J) (n : ℕ) : Finset J :=
  (exists_fastSources hB T f n).choose

theorem fastSources_bound (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f : OriginalRow ℱ μ T J) (n : ℕ) :
    ‖(∑ j ∈ fastSources hB T f n, ito hB j T (f j)) - rowIntegral hB T f‖
      ≤ (1 / 4 : ℝ) ^ n :=
  (exists_fastSources hB T f n).choose_spec

theorem fastSources_gap (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f : OriginalRow ℱ μ T J) (n : ℕ) :
    ‖(∑ j ∈ fastSources hB T f n, ito hB j T (f j))
        - ∑ j ∈ fastSources hB T f (n + 1), ito hB j T (f j)‖
      ≤ 2 * (1 / 4 : ℝ) ^ n := by
  calc _ ≤ ‖(∑ j ∈ fastSources hB T f n, ito hB j T (f j)) - rowIntegral hB T f‖
        + ‖rowIntegral hB T f
          - ∑ j ∈ fastSources hB T f (n + 1), ito hB j T (f j)‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (1 / 4 : ℝ) ^ n + (1 / 4 : ℝ) ^ (n + 1) := by
      gcongr
      · exact fastSources_bound hB T f n
      · rw [norm_sub_rev]
        exact fastSources_bound hB T f (n + 1)
    _ ≤ 2 * (1 / 4 : ℝ) ^ n := by
      rw [pow_succ]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) n]

theorem fastSources_tendsto (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f : OriginalRow ℱ μ T J) :
    Tendsto (fun n ↦ ∑ j ∈ fastSources hB T f n, ito hB j T (f j)) atTop
      (𝓝 (rowIntegral hB T f)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fastSources_bound hB T f)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))

/-- The finite original processes used for the continuous completion. -/
def rowApprox (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f : OriginalRow ℱ μ T J) (n : ℕ) : ℝ≥0 → Ω → ℝ :=
  finiteIntegral B T f (fastSources hB T f n)

theorem rowApprox_continuous (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f : OriginalRow ℱ μ T J) (n : ℕ) :
    ∀ᵐ ω ∂μ, Continuous fun t ↦ rowApprox hB T f n t ω :=
  finiteIntegral_continuous hB T f _

theorem rowApprox_martingale (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f : OriginalRow ℱ μ T J) (n : ℕ) :
    Martingale (rowApprox hB T f n) ℱ μ :=
  finiteIntegral_martingale hB T f _

/-- The exceptional probabilities are summable on the whole time interval. -/
theorem rowApprox_summable_excursion (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f : OriginalRow ℱ μ T J) :
    Summable fun n ↦ μ.real {ω | ∃ t ≤ T, (1 / 2 : ℝ) ^ n
      < |rowApprox hB T f n t ω - rowApprox hB T f (n + 1) t ω|} := by
  refine Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (r := 1 / 4) (by norm_num) (by norm_num)).mul_left 4)
  have hm := (rowApprox_martingale hB T f n).sub (rowApprox_martingale hB T f (n + 1))
  have hc : ∀ᵐ ω ∂μ, Continuous fun t ↦
      rowApprox hB T f n t ω - rowApprox hB T f (n + 1) t ω := by
    filter_upwards [rowApprox_continuous hB T f n,
      rowApprox_continuous hB T f (n + 1)] with ω hn hn1
    exact hn.sub hn1
  have hL2 := (finiteIntegral_memLp hB T f (fastSources hB T f n) T).sub
    (finiteIntegral_memLp hB T f (fastSources hB T f (n + 1)) T)
  refine (martingale_stray hm hc T hL2
    (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ n)).trans ?_
  change (∫ ω, (finiteIntegral B T f (fastSources hB T f n) T ω
    - finiteIntegral B T f (fastSources hB T f (n + 1)) T ω) ^ 2 ∂μ)
      / ((1 / 2 : ℝ) ^ n) ^ 2 ≤ _
  rw [finiteIntegral_terminal_diff_integral]
  calc
    _ ≤ (2 * (1 / 4 : ℝ) ^ n) ^ 2 / ((1 / 2 : ℝ) ^ n) ^ 2 := by
      gcongr
      exact fastSources_gap hB T f n
    _ = 4 * (1 / 4 : ℝ) ^ n := by
      rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, mul_div_assoc,
        ← div_pow, ← div_pow, ← pow_mul, Nat.mul_comm n 2, pow_mul]
      norm_num

end
end MindFormal.GroupsWorld
