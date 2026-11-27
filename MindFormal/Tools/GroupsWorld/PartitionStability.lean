import MindFormal.Tools.GroupsWorld.RowProducts
import StochasticCalculus.QuadraticVariationContract
set_option linter.style.header false

/-! A partition-uniform L¹ estimate at every observation time. Its constant
depends on the full row norms, and never on the original source count. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
open ItoFiltration StochasticCalculus

theorem uniformPartitionTime_eq_unifPart (T : ℝ≥0) (n i : ℕ) :
    uniformPartitionTime T n i = MathFin.QuadraticVariationL2.unifPart T n i := by
  simp only [uniformPartitionTime, MathFin.QuadraticVariationL2.unifPart, div_eq_mul_inv]
  ac_rfl

theorem quadraticVariationApprox_eq {Ω : Type*} (X : ℝ≥0 → Ω → ℝ)
    (T : ℝ≥0) (n : ℕ) :
    quadraticVariationApprox X T n = BrownianFiltration.quadraticSum X T n := by
  funext ω
  simp only [quadraticVariationApprox, BrownianFiltration.quadraticSum,
    uniformPartitionTime_eq_unifPart]

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

theorem rowCont_quadraticVariation_stability (hB : BrownianFiltration μ ℱ B)
    (T t : ℝ≥0) (f g : OriginalRow ℱ μ T J) {n : ℕ} (hn : n ≠ 0) :
    (∫ ω, |quadraticVariationApprox (rowCont hB T f) t n ω -
      quadraticVariationApprox (rowCont hB T g) t n ω| ∂μ) ≤ ‖f - g‖ * ‖f + g‖ := by
  rw [quadraticVariationApprox_eq, quadraticVariationApprox_eq]
  have h := martingale_integral_abs_quadraticSum_sub
    (rowCont_martingale hB T f) (rowCont_martingale hB T g)
    (fun u ↦ rowCont_memLp hB T u f) (fun u ↦ rowCont_memLp hB T u g)
    (.of_forall fun ω ↦ rowCont_zero hB T f ω)
    (.of_forall fun ω ↦ rowCont_zero hB T g ω) t hn
  have hs : (∫ ω, (rowCont hB T f t ω - rowCont hB T g t ω) ^ 2 ∂μ) =
      ‖rowSlice hB T t f - rowSlice hB T t g‖ ^ 2 := by
    rw [← lp_integral_sq]
    apply integral_congr_ae
    filter_upwards [rowCont_version hB T t f, rowCont_version hB T t g,
      Lp.coeFn_sub (rowSlice hB T t f) (rowSlice hB T t g)] with ω hf hg hfg
    rw [hfg, Pi.sub_apply, hf, hg]
  have ha : (∫ ω, (rowCont hB T f t ω + rowCont hB T g t ω) ^ 2 ∂μ) =
      ‖rowSlice hB T t f + rowSlice hB T t g‖ ^ 2 := by
    rw [← lp_integral_sq]
    apply integral_congr_ae
    filter_upwards [rowCont_version hB T t f, rowCont_version hB T t g,
      Lp.coeFn_add (rowSlice hB T t f) (rowSlice hB T t g)] with ω hf hg hfg
    rw [hfg, Pi.add_apply, hf, hg]
  rw [hs, ha, Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, abs_norm, abs_norm] at h
  have hzero : rowSlice hB T t (0 : OriginalRow ℱ μ T J) = 0 := by
    simp only [rowSlice, map_zero]
  have hadd := rowSlice_sub_norm hB T t (f + g) 0
  rw [hzero, sub_zero, sub_zero, rowSlice_add] at hadd
  exact h.trans (mul_le_mul (rowSlice_sub_norm hB T t f g) hadd
    (norm_nonneg _) (norm_nonneg _))

end
end MindFormal.GroupsWorld
