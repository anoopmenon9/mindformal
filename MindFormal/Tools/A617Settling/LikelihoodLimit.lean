import MindFormal.Tools.JointGridChangeMeasure
import MindFormal.Tools.A617Settling.BlockMoments
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
set_option linter.style.header false

/-! Uniform integrability and normalization in a joint predictable likelihood
limit. The convergence of the actual stochastic sums and energies is explicit;
this does not assert a changed Brownian path law without proving its limit. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem uniformIntegrable_of_L2_bound {ι : Type*} (f : ι → Ω → ℝ)
    (hf : ∀ i, MemLp (f i) 2 μ) (C : ℝ≥0)
    (hC : ∀ i, eLpNorm (f i) 2 μ ≤ C) : UniformIntegrable f 1 μ := by
  have hb (δ : ℝ≥0∞) :
      (⨆ (i : ι) (s : Set Ω) (_ : μ s ≤ δ), eLpNorm (f i) 1 (μ.restrict s)) ≤
        C * δ ^ (1 / 2 : ℝ) := by
    apply iSup_le
    intro i
    apply iSup_le
    intro s
    apply iSup_le
    intro hs
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ.restrict s)
      (show (1 : ℝ≥0∞) ≤ 2 by norm_num) (hf i).aestronglyMeasurable.restrict
    have h' : eLpNorm (f i) 1 (μ.restrict s) ≤
        eLpNorm (f i) 2 (μ.restrict s) * (μ s) ^ (1 / 2 : ℝ) := by
      convert h using 1
      norm_num
    exact h'.trans (mul_le_mul
      ((eLpNorm_restrict_le (f i) 2 μ s).trans (hC i))
      (ENNReal.rpow_le_rpow hs (by norm_num)) bot_le bot_le)
  have ht : Tendsto (fun δ : ℝ≥0∞ ↦ (C : ℝ≥0∞) * δ ^ (1 / 2 : ℝ))
      (𝓝 0) (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      mul_zero] using (ENNReal.continuous_const_mul (a := (C : ℝ≥0∞)) ENNReal.coe_ne_top).comp
      (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))) |>.tendsto 0
  refine ⟨?_, C, fun i ↦ ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ ↦ bot_le) hb
  · exact (eLpNorm_le_eLpNorm_of_exponent_le
      (show (1 : ℝ≥0∞) ≤ 2 by norm_num)).trans (hC i)

theorem normalized_L2_limit (f : ℕ → Ω → ℝ) (g : Ω → ℝ)
    (hf : ∀ n, MemLp (f n) 2 μ) (C : ℝ≥0)
    (hC : ∀ n, eLpNorm (f n) 2 μ ≤ C)
    (hmeans : ∀ n, (∫ ω, f n ω ∂μ) = 1)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ f n ω) atTop (𝓝 (g ω))) :
    Integrable g μ ∧ (∫ ω, g ω ∂μ) = 1 ∧
      Tendsto (fun n ↦ eLpNorm (f n - g) 1 μ) atTop (𝓝 0) := by
  have hui := uniformIntegrable_of_L2_bound f hf C hC
  have hg := hui.memLp_of_ae_tendsto hlim
  have hl := tendsto_Lp_finite_of_tendsto_ae (show (1 : ℝ≥0∞) ≤ 1 from le_rfl)
    (by norm_num : (1 : ℝ≥0∞) ≠ ∞) (fun n ↦ (hf n).aestronglyMeasurable) hg hui.1 hlim
  refine ⟨memLp_one_iff_integrable.mp hg, ?_, hl⟩
  have hm := tendsto_integral_of_L1' g
    (Eventually.of_forall fun n ↦ (hf n).integrable (by norm_num)) hl
  simp only [hmeans] at hm
  exact tendsto_nhds_unique hm tendsto_const_nhds

theorem normalized_grid_limit {J : Type*} [Fintype J]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {B : J → ℝ≥0 → Ω → ℝ}
    (hB : BrownianFiltration μ ℱ B)
    (g : ℕ → ℕ → ℝ≥0) (hg : ∀ n, Monotone (g n))
    (ζ : ℕ → ℕ → Ω → J → ℝ)
    (hζ : ∀ n k, Measurable[ℱ (g n k)] (ζ n k)) (N : ℕ → ℕ)
    (V : ℝ) (hV : ∀ n, ∀ᵐ ω ∂μ,
      BrownianFiltration.gridBracket (g n) (ζ n) (N n) ω ≤ V)
    (M Q : Ω → ℝ)
    (hM : ∀ᵐ ω ∂μ, Tendsto
      (fun n ↦ BrownianFiltration.gridSum B (g n) (ζ n) (N n) ω) atTop (𝓝 (M ω)))
    (hQ : ∀ᵐ ω ∂μ, Tendsto
      (fun n ↦ BrownianFiltration.gridBracket (g n) (ζ n) (N n) ω) atTop (𝓝 (Q ω))) :
    Integrable (fun ω ↦ Real.exp (M ω - Q ω / 2)) μ ∧
      (∫ ω, Real.exp (M ω - Q ω / 2) ∂μ) = 1 ∧
      Tendsto (fun n ↦ eLpNorm
        (BrownianFiltration.gridExp B (g n) (ζ n) 1 (N n) -
          fun ω ↦ Real.exp (M ω - Q ω / 2)) 1 μ) atTop (𝓝 0) := by
  let f n := BrownianFiltration.gridExp B (g n) (ζ n) 1 (N n)
  have hf n : MemLp (f n) 2 μ :=
    BrownianFiltration.memLp_gridExp_two hB (hg n) (hζ n) 1 (N n) (hV n)
  let C : ℝ≥0 := ⟨Real.exp V + 1, by positivity⟩
  apply normalized_L2_limit f _ hf C
  · intro n
    rw [← ofReal_lpNorm (hf n), ← ENNReal.ofReal_coe_nnreal (p := C)]
    change ENNReal.ofReal (lpNorm (f n) 2 μ) ≤ ENNReal.ofReal (Real.exp V + 1)
    apply ENNReal.ofReal_le_ofReal
    have hs := BrownianFiltration.integral_gridExp_sq_le
      hB (hg n) (hζ n) 1 (N n) (hV n)
    have he := lpNorm_two_sq (hf n)
    change lpNorm (f n) 2 μ ^ 2 = ∫ ω, f n ω ^ 2 ∂μ at he
    simp only [one_pow, one_mul] at hs
    have hp := Real.exp_pos V
    nlinarith only [hs, he, sq_nonneg (lpNorm (f n) 2 μ - 1),
      lpNorm_nonneg (f := f n) (p := 2) (μ := μ), hp]
  · intro n
    rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun ω ↦ (BrownianFiltration.gridExp_pos B (g n) (ζ n) 1 (N n) ω).le)
      (hf n).aestronglyMeasurable]
    rw [BrownianFiltration.lintegral_gridExp hB (hg n) (hζ n)]
    simp
  · filter_upwards [hM, hQ] with ω hm hq
    simpa only [f, BrownianFiltration.gridExp, one_mul, one_pow, Function.comp_def] using
      Real.continuous_exp.continuousAt.tendsto.comp (hm.sub (hq.div_const 2))

end
end MindFormal.A617Settling
