import MindFormal.Tools.BrownianQuadraticVariation
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import MathFin.Foundations.FiniteMeasureCauchySchwarz
import MathFin.Foundations.ItoIntegralBrownian
import MindFormal.Tools.FiniteVariationQuadraticVariation
set_option linter.style.header false

/-! Expected discrete quadratic variation of an L² martingale. These estimates support the
predictable-L² density route to quadratic variation, without continuous integrand assumptions. -/
namespace MindFormal
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open BrownianFiltration MathFin.QuadraticVariationL2
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ}

/-- The future value paired with an earlier value has the earlier second moment. -/
theorem martingale_integral_mul_eq_sq {M : ℝ≥0 → Ω → ℝ}
    (hm : Martingale M ℱ μ) (hL : ∀ t, MemLp (M t) 2 μ) {s t : ℝ≥0} (hst : s ≤ t) :
    (∫ ω, M t ω * M s ω ∂μ) = ∫ ω, M s ω ^ 2 ∂μ := by
  have hp := condExp_mul_of_stronglyMeasurable_right (hm.stronglyAdapted s)
    ((hL t).integrable_mul (hL s)) (hm.integrable t)
  have he := hp.trans ((hm.2 s t hst).mul (ae_eq_refl (M s)))
  rw [← integral_condExp (ℱ.le s)]
  simpa only [Pi.mul_def, sq] using integral_congr_ae he

/-- The mean squared increment is the increase in the second moment. -/
theorem martingale_integral_increment_sq {M : ℝ≥0 → Ω → ℝ}
    (hm : Martingale M ℱ μ) (hL : ∀ t, MemLp (M t) 2 μ) {s t : ℝ≥0} (hst : s ≤ t) :
    (∫ ω, (M t ω - M s ω) ^ 2 ∂μ) =
      (∫ ω, M t ω ^ 2 ∂μ) - ∫ ω, M s ω ^ 2 ∂μ := by
  have ht := (hL t).integrable_sq
  have hs := (hL s).integrable_sq
  have hp : Integrable (fun ω ↦ 2 * (M t ω * M s ω)) μ :=
    ((hL t).integrable_mul (hL s)).const_mul 2
  have he : (fun ω ↦ (M t ω - M s ω) ^ 2) =
      fun ω ↦ (M t ω ^ 2 + M s ω ^ 2) - 2 * (M t ω * M s ω) := by funext ω; ring
  have hsum : Integrable (fun ω ↦ M t ω ^ 2 + M s ω ^ 2) μ := ht.add hs
  rw [he, integral_sub hsum hp, integral_add ht hs, integral_const_mul,
    martingale_integral_mul_eq_sq hm hL hst]
  ring

/-- Expected squared increments telescope on every finite increasing time grid. -/
theorem martingale_sum_integral_increment_sq {M : ℝ≥0 → Ω → ℝ}
    (hm : Martingale M ℱ μ) (hL : ∀ t, MemLp (M t) 2 μ)
    (g : ℕ → ℝ≥0) (hg : Monotone g) (n : ℕ) :
    (∑ k ∈ Finset.range n, ∫ ω, (M (g (k+1)) ω - M (g k) ω) ^ 2 ∂μ) =
      (∫ ω, M (g n) ω ^ 2 ∂μ) - ∫ ω, M (g 0) ω ^ 2 ∂μ := by
  simp_rw [martingale_integral_increment_sq hm hL (hg (Nat.le_succ _))]
  exact Finset.sum_range_sub (fun k ↦ ∫ ω, M (g k) ω ^ 2 ∂μ) n

/-- Expected quadratic variation on every uniform partition equals the terminal second
moment for an L² martingale starting at zero. The number of cells does not enter the bound. -/
theorem martingale_integral_quadraticSum {M : ℝ≥0 → Ω → ℝ}
    (hm : Martingale M ℱ μ) (hL : ∀ t, MemLp (M t) 2 μ)
    (h0 : M 0 =ᵐ[μ] fun _ ↦ 0) (T : ℝ≥0) {n : ℕ} (hn : n ≠ 0) :
    (∫ ω, BrownianFiltration.quadraticSum M T n ω ∂μ) = ∫ ω, M T ω ^ 2 ∂μ := by
  unfold BrownianFiltration.quadraticSum
  have hi (k : ℕ) : Integrable
      (fun ω ↦ (M (unifPart T n (k+1)) ω - M (unifPart T n k) ω)^2) μ :=
    ((hL _).sub (hL _)).integrable_sq
  rw [integral_finsetSum _ (fun k _ ↦ hi k),
    martingale_sum_integral_increment_sq hm hL _
      (MathFin.ItoIntegralBrownian.unifPart_mono T n)]
  simp only [unifPart, Nat.cast_zero, zero_mul, zero_div,
    div_self (by exact_mod_cast hn : (n : ℝ≥0) ≠ 0), one_mul]
  have hz : (∫ ω, M 0 ω ^ 2 ∂μ) = 0 := by
    calc _ = ∫ _ω : Ω, (0 : ℝ) ∂μ := integral_congr_ae (h0.mono fun ω hω ↦ by rw [hω]; norm_num)
         _ = 0 := integral_zero _ _
  rw [hz, sub_zero]

/-- The discrete quadratic variation is uniformly stable in the terminal L² martingale
norm. This is the estimate needed to pass from elementary to arbitrary predictable loadings. -/
theorem martingale_integral_abs_quadraticSum_sub {M N : ℝ≥0 → Ω → ℝ}
    (hM : Martingale M ℱ μ) (hN : Martingale N ℱ μ)
    (hML : ∀ t, MemLp (M t) 2 μ) (hNL : ∀ t, MemLp (N t) 2 μ)
    (hM0 : M 0 =ᵐ[μ] fun _ ↦ 0) (hN0 : N 0 =ᵐ[μ] fun _ ↦ 0)
    (T : ℝ≥0) {n : ℕ} (hn : n ≠ 0) :
    (∫ ω, |BrownianFiltration.quadraticSum M T n ω -
      BrownianFiltration.quadraticSum N T n ω| ∂μ) ≤
      Real.sqrt (∫ ω, (M T ω - N T ω)^2 ∂μ) *
        Real.sqrt (∫ ω, (M T ω + N T ω)^2 ∂μ) := by
  have hi {X : ℝ≥0 → Ω → ℝ} (hX : ∀ t, MemLp (X t) 2 μ) :
      Integrable (BrownianFiltration.quadraticSum X T n) μ := by
    exact integrable_finsetSum _ fun k _ ↦ ((hX _).sub (hX _)).integrable_sq
  have hpos (X : ℝ≥0 → Ω → ℝ) (ω : Ω) :
      0 ≤ BrownianFiltration.quadraticSum X T n ω := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hs {X : ℝ≥0 → Ω → ℝ} (hX : ∀ t, MemLp (X t) 2 μ) :
      MemLp (fun ω ↦ Real.sqrt (BrownianFiltration.quadraticSum X T n ω)) 2 μ := by
    apply (memLp_two_iff_integrable_sq
      (Real.continuous_sqrt.comp_aestronglyMeasurable (hi hX).aestronglyMeasurable)).mpr
    simpa only [Real.sq_sqrt (hpos X _)] using hi hX
  have he (ω : Ω) : BrownianFiltration.quadraticSum M T n ω -
      BrownianFiltration.quadraticSum N T n ω =
      covariationSum (M-N) (M+N) T n ω := by
    simp only [BrownianFiltration.quadraticSum, covariationSum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    simp only [Pi.sub_apply, Pi.add_apply]
    ring
  have hML' := fun t ↦ (hML t).sub (hNL t)
  have hNL' := fun t ↦ (hML t).add (hNL t)
  have h0sub : (M-N) 0 =ᵐ[μ] fun _ ↦ 0 := by
    filter_upwards [hM0, hN0] with ω hω hω'
    simp [hω, hω']
  have h0add : (M+N) 0 =ᵐ[μ] fun _ ↦ 0 := by
    filter_upwards [hM0, hN0] with ω hω hω'
    simp [hω, hω']
  calc
    _ ≤ ∫ ω, |Real.sqrt (BrownianFiltration.quadraticSum (M-N) T n ω) *
        Real.sqrt (BrownianFiltration.quadraticSum (M+N) T n ω)| ∂μ := by
      apply integral_mono ((hi hML).sub (hi hNL)).abs
        ((hs hML').integrable_mul (hs hNL')).abs
      intro ω
      change |BrownianFiltration.quadraticSum M T n ω -
        BrownianFiltration.quadraticSum N T n ω| ≤
        |Real.sqrt (BrownianFiltration.quadraticSum (M-N) T n ω) *
          Real.sqrt (BrownianFiltration.quadraticSum (M+N) T n ω)|
      rw [he, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
      exact abs_covariationSum_le (M-N) (M+N) T n ω
    _ ≤ Real.sqrt (∫ ω, (M T ω - N T ω)^2 ∂μ) *
        Real.sqrt (∫ ω, (M T ω + N T ω)^2 ∂μ) := by
      have h := MathFin.integral_abs_mul_le_sqrt_mul_sqrt (hs hML') (hs hNL')
      simp_rw [Real.sq_sqrt (hpos _ _)] at h
      change (∫ ω, |Real.sqrt (BrownianFiltration.quadraticSum (M-N) T n ω) *
        Real.sqrt (BrownianFiltration.quadraticSum (M+N) T n ω)| ∂μ) ≤
        Real.sqrt (∫ ω, BrownianFiltration.quadraticSum (M-N) T n ω ∂μ) *
          Real.sqrt (∫ ω, BrownianFiltration.quadraticSum (M+N) T n ω ∂μ) at h
      rw [martingale_integral_quadraticSum (hM.sub hN) hML' h0sub T hn,
        martingale_integral_quadraticSum (hM.add hN) hNL' h0add T hn] at h
      exact h

end
end MindFormal
