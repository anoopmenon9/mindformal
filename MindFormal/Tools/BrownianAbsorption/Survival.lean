import MindFormal.Tools.BrownianAbsorption.AbelKernel
import MindFormal.Tools.BrownianAbsorption.KilledMoments
import MindFormal.Tools.BrownianAbsorption.Series
import Mathlib.Analysis.Normed.Group.Tannery
set_option linter.style.header false

/-! Identification of the strict whole-path Brownian survival mass. Abel
regularization permits integration of the eigenfunction expansion before
dominated convergence removes the regularization. -/

namespace MindFormal.BrownianAbsorption
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

variable {Ω J : Type*} [MeasurableSpace Ω] [Finite J]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {B : J → ℝ≥0 → Ω → ℝ}

/-- 02.20 / 03.19: integrating the absolutely convergent regularized
cosine expansion against the actual killed Brownian endpoint gives its
regularized heat series. No endpoint-density or survival-mass hold is used. -/
theorem integral_abelKernel (hB : BrownianFiltration μ ℱ B) (j : J)
    (hc : ∀ ω, Continuous (fun t ↦ B j t ω)) (H : ℝ≥0) {r ρ : ℝ}
    (hr : 0 < r) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    (∫ ω in tube (B j) H r, abelKernel ρ (Real.pi / (2 * r) * B j H ω) ∂μ) =
      ∑' m : ℕ, (-1 : ℝ) ^ m * ρ ^ (2 * m + 1) * magnitude (ell (H : ℝ) r) m := by
  let A := tube (B j) H r
  let F : ℕ → Ω → ℝ := fun m ω ↦ (-1 : ℝ) ^ m * ρ ^ (2 * m + 1) /
    (2 * m + 1 : ℕ) *
      Real.cos ((2 * m + 1 : ℕ) * (Real.pi / (2 * r) * B j H ω))
  have hs := hasSum_integral_of_dominated_convergence (μ := μ.restrict A)
    (F := F) (f := fun ω ↦ abelKernel ρ (Real.pi / (2*r) * B j H ω))
    (fun m _ ↦ ρ ^ m)
    (fun m ↦ by
      have hm := hB.measurable j H
      exact (by fun_prop : Measurable (F m)).aestronglyMeasurable)
    (fun m ↦ Eventually.of_forall fun ω ↦ norm_abelTerm_le hρ₀ hρ₁ m _)
    (Eventually.of_forall fun _ ↦ summable_geometric_of_lt_one hρ₀ hρ₁)
    (integrable_const _)
    (Eventually.of_forall fun ω ↦ hasSum_abelKernel hρ₀ hρ₁ _)
  rw [← hs.tsum_eq]
  apply tsum_congr
  intro m
  dsimp [F]
  rw [integral_const_mul]
  have hf : (fun ω ↦ Real.cos ((2 * m + 1 : ℕ) *
      (Real.pi / (2*r) * B j H ω))) =
      fun ω ↦ Real.cos (((2 * m + 1 : ℕ) : ℝ) * Real.pi / (2*r) * B j H ω) := by
    ext ω
    congr 1
    ring
  rw [hf, integral_killed_cos hB j hc H hr]
  have he : -(H : ℝ) * (((2 * m + 1 : ℕ) : ℝ) * Real.pi / (2*r)) ^ 2 / 2 =
      -((2 * (m : ℝ) + 1) ^ 2) * ell (H : ℝ) r := by
    unfold ell
    push_cast
    field_simp
    ring
  rw [he]
  unfold magnitude
  push_cast
  ring

/-- 02.20 / 03.19: for a continuous coordinate of an actual joint
Brownian filtration, the strict whole-path survival probability is exactly
the absorbing-interval series. Positive horizon and radius justify absolute
convergence; terminal boundary contact is excluded by the tube definition. -/
theorem measure_tube_eq_series (hB : BrownianFiltration μ ℱ B) (j : J)
    (hc : ∀ ω, Continuous (fun t ↦ B j t ω)) {H : ℝ≥0} (hH : 0 < H)
    {r : ℝ} (hr : 0 < r) :
    μ.real (tube (B j) H r) = survivalSeries (ell (H : ℝ) r) := by
  let ρ : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 1)
  have hρ₀ (n : ℕ) : 0 ≤ ρ n := by
    dsimp [ρ]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [sub_nonneg]
    exact (div_le_one (by positivity)).2 (by linarith)
  have hρ₁ (n : ℕ) : ρ n < 1 := by
    dsimp [ρ]
    exact sub_lt_self _ (by positivity)
  have hρ : Tendsto ρ atTop (𝓝 1) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
  let A := tube (B j) H r
  have hA : MeasurableSet A := measurableSet_tube (hB.measurable j) hc H r
  have hcos : ∀ᵐ ω ∂μ.restrict A, 0 < Real.cos (Real.pi / (2*r) * B j H ω) := by
    filter_upwards [ae_restrict_mem hA] with ω hω
    have hx : |B j H ω| < r := hω H le_rfl
    have hk : 0 < Real.pi / (2*r) := by positivity
    have ht : |Real.pi / (2*r) * B j H ω| < Real.pi / 2 := by
      calc
        _ = Real.pi / (2*r) * |B j H ω| := by
          rw [abs_mul, abs_of_pos hk]
        _ < Real.pi / (2*r) * r := mul_lt_mul_of_pos_left hx hk
        _ = Real.pi / 2 := by field_simp
    exact Real.cos_pos_of_mem_Ioo (abs_lt.mp ht)
  have hi := tendsto_integral_of_dominated_convergence (μ := μ.restrict A)
    (F := fun n ω ↦ abelKernel (ρ n) (Real.pi / (2*r) * B j H ω))
    (f := fun _ ↦ Real.pi / 4) (fun _ ↦ Real.pi / 2)
    (fun n ↦ ((measurable_abelKernel (hρ₀ n) (hρ₁ n)).comp
      ((hB.measurable j H).const_mul _)).aestronglyMeasurable)
    (integrable_const _)
    (fun n ↦ Eventually.of_forall fun ω ↦ norm_abelKernel_le _ _)
    (hcos.mono fun ω hω ↦ (tendsto_abelKernel hω).comp hρ)
  have ha : 0 < ell (H : ℝ) r := ell_pos (by exact_mod_cast hH) hr
  have hs := tendsto_tsum_of_dominated_convergence
    (f := fun n m ↦ (-1 : ℝ) ^ m * (ρ n) ^ (2*m+1) * magnitude (ell (H : ℝ) r) m)
    (g := fun m ↦ (-1 : ℝ) ^ m * magnitude (ell (H : ℝ) r) m)
    (summable_magnitude ha)
    (fun m ↦ by
      simpa using (tendsto_const_nhds.mul (hρ.pow (2*m+1))).mul_const
        (magnitude (ell (H : ℝ) r) m))
    (Eventually.of_forall fun n m ↦ by
      simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        one_mul, abs_of_nonneg (hρ₀ n), abs_of_pos (magnitude_pos _ _)]
      exact mul_le_of_le_one_left (magnitude_pos _ _).le
        (pow_le_one₀ (hρ₀ n) (hρ₁ n).le))
  have heq : μ.real A * (Real.pi / 4) =
      ∑' m : ℕ, (-1 : ℝ) ^ m * magnitude (ell (H : ℝ) r) m := by
    apply tendsto_nhds_unique _ hs
    simpa only [A, integral_abelKernel hB j hc H hr (hρ₀ _) (hρ₁ _),
      integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul] using hi
  unfold survivalSeries
  rw [← heq]
  dsimp [A]
  field_simp

/-- 02.20 / 03.19: the exact source two-term factor is a strictly positive
lower bound for the actual whole-path Brownian survival probability at a
positive horizon and radius. -/
theorem lowerFactor_le_measure_tube (hB : BrownianFiltration μ ℱ B) (j : J)
    (hc : ∀ ω, Continuous (fun t ↦ B j t ω)) {H : ℝ≥0} (hH : 0 < H)
    {r : ℝ} (hr : 0 < r) :
    0 < lowerFactor (ell (H : ℝ) r) ∧
      lowerFactor (ell (H : ℝ) r) ≤ μ.real (tube (B j) H r) := by
  have ha := ell_pos (show (0 : ℝ) < H by exact_mod_cast hH) hr
  rw [measure_tube_eq_series hB j hc hH hr]
  exact ⟨lowerFactor_pos ha, lowerFactor_le_series ha⟩

end
end MindFormal.BrownianAbsorption
