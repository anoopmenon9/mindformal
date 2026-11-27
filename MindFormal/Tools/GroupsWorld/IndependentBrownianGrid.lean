import MindFormal.Tools.BrownianQuadraticVariation
import StochasticCalculus.QuadraticVariation
set_option linter.style.header false

/-! Cross sums of independent original sources on deterministic grids.
The sample space has no Gaussian or vector-space assumption. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
open StochasticCalculus

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {B C : ℝ≥0 → Ω → ℝ}

theorem brownian_increment_product_memLp
    (hB : IsPreBrownianReal B μ) (hC : IsPreBrownianReal C μ)
    (a b c d : ℝ≥0) :
    MemLp (fun ω ↦ (B b ω - B a ω) * (C d ω - C c ω)) 2 μ := by
  let : ENNReal.HolderTriple 4 4 2 := ⟨by
    have h2 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
    have ht : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
    rw [show (4 : ℝ≥0∞) = 2 * 2 from by norm_num,
      ENNReal.mul_inv (Or.inl h2) (Or.inl ht), ← two_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel h2 ht, one_mul]⟩
  exact (MathFin.QuadraticVariationL2.memLp_increment_four hB a b).mul
    (MathFin.QuadraticVariationL2.memLp_increment_four hC c d)

theorem independent_brownian_grid_cross_moment
    (hB : IsPreBrownianReal B μ) (hC : IsPreBrownianReal C μ)
    (hBm : ∀ t, Measurable (B t)) (hCm : ∀ t, Measurable (C t))
    (hind : IndepFun (fun ω t ↦ B t ω) (fun ω t ↦ C t ω) μ)
    (s u : ℕ → ℝ≥0) (hs : Monotone s) (hu : Monotone u) (n : ℕ) :
    (∫ ω, (∑ i ∈ Finset.range n,
      (B (s (i + 1)) ω - B (s i) ω) *
      (C (u (i + 1)) ω - C (u i) ω)) ^ 2 ∂μ) =
      ∑ i ∈ Finset.range n,
        ((s (i + 1) : ℝ) - s i) * ((u (i + 1) : ℝ) - u i) := by
  let : IsProbabilityMeasure μ := hB.isGaussianProcess.isProbabilityMeasure
  let Y : ℕ → Ω → ℝ := fun i ω ↦
    (B (s (i + 1)) ω - B (s i) ω) * (C (u (i + 1)) ω - C (u i) ω)
  have hY (i) : MemLp (Y i) 2 μ :=
    brownian_increment_product_memLp hB hC _ _ _ _
  have hint (i j) : Integrable (fun ω ↦ Y i ω * Y j ω) μ :=
    (hY i).integrable_mul (hY j)
  have hfactor (i j) : (∫ ω, Y i ω * Y j ω ∂μ) =
      (∫ ω, (B (s (i + 1)) ω - B (s i) ω) *
        (B (s (j + 1)) ω - B (s j) ω) ∂μ) *
      (∫ ω, (C (u (i + 1)) ω - C (u i) ω) *
        (C (u (j + 1)) ω - C (u j) ω) ∂μ) := by
    have hi := hind.comp
      (φ := fun x : ℝ≥0 → ℝ ↦ (x (s (i + 1)) - x (s i)) *
        (x (s (j + 1)) - x (s j)))
      (ψ := fun x : ℝ≥0 → ℝ ↦ (x (u (i + 1)) - x (u i)) *
        (x (u (j + 1)) - x (u j))) (by fun_prop) (by fun_prop)
    have hfact := hi.integral_fun_mul_eq_mul_integral
      (by exact ((hBm _).sub (hBm _)).mul ((hBm _).sub (hBm _))
        |>.aestronglyMeasurable)
      (by exact ((hCm _).sub (hCm _)).mul ((hCm _).sub (hCm _))
        |>.aestronglyMeasurable)
    simp only [Function.comp_apply] at hfact
    rw [← hfact]
    apply integral_congr_ae
    exact .of_forall fun ω ↦ by dsimp only [Y, Function.comp_apply]; ring
  have hoff (i j : ℕ) (hij : i ≠ j) : (∫ ω, Y i ω * Y j ω ∂μ) = 0 := by
    rw [hfactor]
    suffices (∫ ω, (B (s (i + 1)) ω - B (s i) ω) *
        (B (s (j + 1)) ω - B (s j) ω) ∂μ) = 0 by rw [this, zero_mul]
    rw [MathFin.WienerIntegralL2.covariance_increment_aux hB _ _ _ _
      (hs (Nat.le_succ i)) (hs (Nat.le_succ j))]
    apply max_eq_left
    rcases lt_or_gt_of_ne hij with hij | hji
    · have hle : (s (i + 1) : ℝ) ≤ s j := by exact_mod_cast hs (Nat.succ_le_of_lt hij)
      exact sub_nonpos.mpr ((min_le_left _ _).trans (hle.trans (le_max_right _ _)))
    · have hle : (s (j + 1) : ℝ) ≤ s i := by exact_mod_cast hs (Nat.succ_le_of_lt hji)
      exact sub_nonpos.mpr ((min_le_right _ _).trans (hle.trans (le_max_left _ _)))
  have hdiag (i) : (∫ ω, Y i ω * Y i ω ∂μ) =
      ((s (i + 1) : ℝ) - s i) * ((u (i + 1) : ℝ) - u i) := by
    rw [hfactor]
    simp_rw [← pow_two]
    rw [MathFin.ItoIsometryAdapted.integral_increment_sq hB (hs (Nat.le_succ i)),
      MathFin.ItoIsometryAdapted.integral_increment_sq hC (hu (Nat.le_succ i))]
  change (∫ ω, (∑ i ∈ Finset.range n, Y i ω) ^ 2 ∂μ) = _
  simp_rw [sq, Finset.sum_mul_sum]
  rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hint i j))]
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_finsetSum _ (fun j _ ↦ hint i j),
    Finset.sum_eq_single i (fun j _ hji ↦ hoff i j hji.symm) (fun h ↦ (h hi).elim), hdiag]

end
end MindFormal.GroupsWorld
