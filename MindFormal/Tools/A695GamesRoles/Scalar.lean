import MindFormal.Tools.A695GamesRoles.Prediction
import MindFormal.Tools.A617Market.Gaussian

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A695GamesRoles
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

theorem normalCDF_lipschitz (x y : ℝ) :
    |A617Market.normalCDF x-A617Market.normalCDF y| ≤
      (Real.sqrt (2*Real.pi))⁻¹*|x-y| := by
  have bound (z : ℝ) : ‖gaussianPDFReal 0 1 z‖ ≤ (Real.sqrt (2*Real.pi))⁻¹ := by
    rw [Real.norm_eq_abs, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg z]))
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Set.univ) (f := MarketResponseCalculus.standardCDF)
    (fun z _ ↦ (MarketResponseCalculus.standardCDF_derivative z).hasDerivWithinAt)
    (fun z _ ↦ bound z) (convex_univ : Convex ℝ (Set.univ : Set ℝ))
    (x := y) (y := x) (mem_univ _) (mem_univ _)
  simpa only [Real.norm_eq_abs] using h

theorem scalar_response_rate {ρ target initial scale : ℝ} (hs : 0 < scale) (n : ℕ) :
    |A617Market.normalCDF (acquiredMean ρ target initial n/scale)-
      A617Market.normalCDF (target/scale)| ≤
      (Real.sqrt (2*Real.pi))⁻¹/scale * |initial-target| * |ρ|^n := by
  have h := normalCDF_lipschitz (acquiredMean ρ target initial n/scale) (target/scale)
  rw [← sub_div, abs_div, abs_of_pos hs, acquiredMean_error] at h
  convert h using 1; ring

theorem scalar_response_increases {ρ target initial scale : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (ht : initial < target) (hs : 0 < scale) (n : ℕ) :
    A617Market.normalCDF (acquiredMean ρ target initial n/scale) <
      A617Market.normalCDF (acquiredMean ρ target initial (n+1)/scale) := by
  apply A617Market.normalCDF_strictMono
  apply (div_lt_div_iff_of_pos_right hs).mpr
  have hi := acquiredMean_increment ρ target initial n
  have hp : 0 < (1-ρ)*ρ^n*(target-initial) := by positivity
  linarith

theorem scalar_response_limit {ρ target initial scale : ℝ}
    (hρ : |ρ| < 1) (_hs : scale ≠ 0) :
    Tendsto (fun n ↦ A617Market.normalCDF (acquiredMean ρ target initial n/scale))
      atTop (𝓝 (A617Market.normalCDF (target/scale))) := by
  have hz : Tendsto (fun n : ℕ ↦ ρ^n) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_abs_lt_one hρ
  have hm : Tendsto (acquiredMean ρ target initial) atTop (𝓝 target) := by
    change Tendsto (fun n ↦ target+(initial-target)*ρ^n) atTop (𝓝 target)
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hz)
  exact (MarketResponseCalculus.standardCDF_derivative (target/scale)).continuousAt.tendsto.comp
    (hm.div_const scale)

def continuationGap (low stop high θ : ℝ) : ℝ :=
  (1-θ)*low+θ*high-stop

theorem continuation_threshold {low stop high θ : ℝ} (hlh : low < high) :
    0 < continuationGap low stop high θ ↔ (stop-low)/(high-low) < θ := by
  rw [div_lt_iff₀ (sub_pos.mpr hlh)]
  unfold continuationGap
  constructor <;> intro h <;> nlinarith

theorem passing_majority {scale target : ℝ} (hs : 0 < scale) (ht : 0 < target) :
    1/2 < A617Market.normalCDF (target/scale) := by
  rw [← A617Market.normalCDF_zero]
  exact A617Market.normalCDF_strictMono (div_pos ht hs)

/-- One step of the retained scalar III comparison. The old contrast and
the new private Gaussian innovation are independent in this named corner. -/
theorem scalar_gaussian_step {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X ε : Ω → ℝ} {ρ mean target : ℝ} {v w : ℝ≥0}
    (hX : HasLaw X (gaussianReal mean v) μ)
    (hε : HasLaw ε (gaussianReal 0 w) μ) (hi : IndepFun X ε μ)
    (balance : NNReal.mk (ρ^2) (sq_nonneg ρ)*v+w=v) :
    HasLaw (fun ω ↦ ρ*X ω+(1-ρ)*target+ε ω)
      (gaussianReal (ρ*mean+(1-ρ)*target) v) μ := by
  have hc := gaussianReal_add_const (gaussianReal_const_mul hX ρ) ((1-ρ)*target)
  have hn := gaussianReal_add_gaussianReal_of_indepFun
    (hi.comp (φ := fun x ↦ ρ*x+(1-ρ)*target) (ψ := id) (by fun_prop) measurable_id) hc hε
  refine ⟨((hX.aemeasurable.const_mul ρ).add_const _).add hε.aemeasurable, ?_⟩
  simpa only [Function.comp_def, id_eq, Pi.add_def, add_zero, balance] using hn

theorem scalar_gaussian_path {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (Z ε : ℕ → Ω → ℝ) (ρ target initial : ℝ) (v w : ℝ≥0)
    (h0 : HasLaw (Z 0) (gaussianReal initial v) μ)
    (hε : ∀ j, HasLaw (ε j) (gaussianReal 0 w) μ)
    (hi : ∀ j, IndepFun (Z j) (ε j) μ)
    (step : ∀ j, Z (j+1) =ᵐ[μ] fun ω ↦ ρ*Z j ω+(1-ρ)*target+ε j ω)
    (balance : NNReal.mk (ρ^2) (sq_nonneg ρ)*v+w=v) :
    ∀ j, HasLaw (Z j) (gaussianReal (acquiredMean ρ target initial j) v) μ := by
  intro j
  induction j with
  | zero => simpa only [acquiredMean_zero] using h0
  | succ j ih =>
    have h := scalar_gaussian_step (target := target) ih (hε j) (hi j) balance
    rw [← acquiredMean_step] at h
    exact h.congr (step j)

end
end MindFormal.A695GamesRoles
