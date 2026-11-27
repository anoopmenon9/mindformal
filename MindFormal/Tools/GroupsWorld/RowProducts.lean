import MindFormal.Tools.GroupsWorld.RowBand
import MindFormal.Tools.GroupsWorld.RowLinearity
import MindFormal.Tools.MartingaleQuadraticSums
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! Cross-isometry, L¹ product control, and partition-uniform stability.
The last estimate passes quadratic sums to a countable row limit; the
identification of their limit with integrated covariance is separate. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal InnerProductSpace Topology
open ItoFiltration

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

theorem rowCont_memLp (hB : BrownianFiltration μ ℱ B) (T t : ℝ≥0)
    (f : OriginalRow ℱ μ T J) : MemLp (rowCont hB T f t) 2 μ :=
  (Lp.memLp _).ae_eq (rowCont_version hB T t f).symm

theorem rowIntegral_inner (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f g : OriginalRow ℱ μ T J) :
    (∫ ω, rowIntegral hB T f ω * rowIntegral hB T g ω ∂μ) =
      ∑' j, ⟪f j, g j⟫_ℝ := by
  have h := (rowIntegral hB T).inner_map_map f g
  rw [L2.inner_def] at h
  change (∫ ω, ⟪rowIntegral hB T f ω, rowIntegral hB T g ω⟫_ℝ ∂μ) =
    ∑' j, ⟪f j, g j⟫_ℝ at h
  simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using h

theorem integral_test_row_increment_mul (hB : BrownianFiltration μ ℱ B)
    {T a b : ℝ≥0} (hab : a ≤ b) (hbT : b ≤ T) (Z : Ω → ℝ)
    (hZ : Measurable[ℱ a] Z) {C : ℝ} (hC : ∀ ω, |Z ω| ≤ C)
    (f g : OriginalRow ℱ μ T J) :
    (∫ ω, Z ω ^ 2 * (rowCont hB T f b ω - rowCont hB T f a ω) *
      (rowCont hB T g b ω - rowCont hB T g a ω) ∂μ) =
      ∑' j, ⟪mulBand T hab Z hZ hC (f j), mulBand T hab Z hZ hC (g j)⟫_ℝ := by
  calc
    _ = ∫ ω, rowIntegral hB T (rowBand T hab Z hZ hC f) ω *
        rowIntegral hB T (rowBand T hab Z hZ hC g) ω ∂μ := by
      apply integral_congr_ae
      filter_upwards [rowIntegral_band_ae hB hab hbT Z hZ hC f,
        rowIntegral_band_ae hB hab hbT Z hZ hC g] with ω hf hg
      rw [hf, hg]
      ring
    _ = _ := by
      simpa only [rowBand, mapRow_apply] using
        rowIntegral_inner hB T (rowBand T hab Z hZ hC f) (rowBand T hab Z hZ hC g)

omit [IsProbabilityMeasure μ] in
theorem lp_integral_abs_mul_le (f g : Lp ℝ 2 μ) :
    (∫ ω, |f ω * g ω| ∂μ) ≤ ‖f‖ * ‖g‖ := by
  have h := MathFin.integral_abs_mul_le_sqrt_mul_sqrt (Lp.memLp f) (Lp.memLp g)
  simpa only [lp_integral_sq, Real.sqrt_sq_eq_abs, abs_norm] using h

omit [IsProbabilityMeasure μ] in
theorem lp_integral_abs_product_sub (f g u v : Lp ℝ 2 μ) :
    (∫ ω, |f ω * g ω - u ω * v ω| ∂μ) ≤
      ‖f - u‖ * ‖g‖ + ‖u‖ * ‖g - v‖ := by
  have hi₁ := (Lp.memLp (f - u)).integrable_mul (Lp.memLp g)
  have hi₂ := (Lp.memLp u).integrable_mul (Lp.memLp (g - v))
  have he : (fun ω ↦ f ω * g ω - u ω * v ω) =ᵐ[μ]
      fun ω ↦ (f - u) ω * g ω + u ω * (g - v) ω := by
    filter_upwards [Lp.coeFn_sub f u, Lp.coeFn_sub g v] with ω hfu hgv
    rw [hfu, hgv, Pi.sub_apply, Pi.sub_apply]
    ring
  calc
    _ = ∫ ω, |(f - u) ω * g ω + u ω * (g - v) ω| ∂μ :=
      integral_congr_ae (he.fun_comp abs)
    _ ≤ ∫ ω, |(f - u) ω * g ω| + |u ω * (g - v) ω| ∂μ :=
      integral_mono (hi₁.add hi₂).abs (hi₁.abs.add hi₂.abs) (fun ω ↦ abs_add_le _ _)
    _ = _ := integral_add hi₁.abs hi₂.abs
    _ ≤ _ := add_le_add (lp_integral_abs_mul_le _ _) (lp_integral_abs_mul_le _ _)

theorem rowCont_quadraticSum_stability (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f g : OriginalRow ℱ μ T J) {n : ℕ} (hn : n ≠ 0) :
    (∫ ω, |BrownianFiltration.quadraticSum (rowCont hB T f) T n ω -
      BrownianFiltration.quadraticSum (rowCont hB T g) T n ω| ∂μ) ≤
        ‖f - g‖ * ‖f + g‖ := by
  have h := martingale_integral_abs_quadraticSum_sub
    (rowCont_martingale hB T f) (rowCont_martingale hB T g)
    (fun t ↦ rowCont_memLp hB T t f) (fun t ↦ rowCont_memLp hB T t g)
    (Eventually.of_forall fun ω ↦ rowCont_zero hB T f ω)
    (Eventually.of_forall fun ω ↦ rowCont_zero hB T g ω) T hn
  have hs : (∫ ω, (rowCont hB T f T ω - rowCont hB T g T ω) ^ 2 ∂μ) = ‖f - g‖ ^ 2 := by
    rw [← rowIntegral_sub_norm hB T f g, ← lp_integral_sq]
    apply integral_congr_ae
    filter_upwards [rowCont_terminal hB T f, rowCont_terminal hB T g,
      Lp.coeFn_sub (rowIntegral hB T f) (rowIntegral hB T g)] with ω hf hg hfg
    rw [hfg, Pi.sub_apply, hf, hg]
  have ha : (∫ ω, (rowCont hB T f T ω + rowCont hB T g T ω) ^ 2 ∂μ) = ‖f + g‖ ^ 2 := by
    rw [← (rowIntegral hB T).norm_map (f + g), map_add, ← lp_integral_sq]
    apply integral_congr_ae
    filter_upwards [rowCont_terminal hB T f, rowCont_terminal hB T g,
      Lp.coeFn_add (rowIntegral hB T f) (rowIntegral hB T g)] with ω hf hg hfg
    rw [hfg, Pi.add_apply, hf, hg]
  simpa only [hs, ha, Real.sqrt_sq_eq_abs, abs_norm] using h

end
end MindFormal.GroupsWorld
