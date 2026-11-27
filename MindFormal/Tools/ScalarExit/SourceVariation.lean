import MindFormal.Tools.ScalarExit.WeightedVariation
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.ScalarExit
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open MathFin.QuadraticVariationL2 MathFin.ItoIntegralBrownian
open BrownianFiltration

/-- Mean-square convergence is convergence in probability, with its L2
membership included explicitly so a nonintegrable integral cannot be zero. -/
theorem inMeasure_of_meanSquare {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → ℝ} {g : Ω → ℝ} (hm : ∀ n, MemLp (fun ω ↦ f n ω-g ω) 2 μ)
    (h : Tendsto (fun n ↦ ∫ ω, (f n ω-g ω)^2 ∂μ) atTop (𝓝 0)) :
    TendstoInMeasure μ f atTop g := by
  apply tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2:ℝ≥0∞) ≠ 0)
  have he (n) : eLpNorm (fun ω ↦ f n ω-g ω) 2 μ =
      ENNReal.ofReal (Real.sqrt (∫ ω, (f n ω-g ω)^2 ∂μ)) := by
    rw [(hm n).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
      ENNReal.toReal_ofNat, ← one_div, ← Real.sqrt_eq_rpow]
    congr 2
    apply integral_congr_ae
    exact .of_forall fun ω ↦ by simp [Real.norm_eq_abs]
  have hl := ENNReal.tendsto_ofReal h.sqrt
  change Tendsto (fun n ↦ eLpNorm (fun ω ↦ f n ω-g ω) 2 μ) atTop (𝓝 0)
  simpa only [he,Real.sqrt_zero,ENNReal.ofReal_zero] using hl

theorem inMeasure_const_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hm : ∀ n, AEMeasurable (f n) μ) (h : TendstoInMeasure μ f atTop g) (c : ℝ) :
    TendstoInMeasure μ (fun n ω ↦ c*f n ω) atTop (fun ω ↦ c*g ω) := by
  exact tendstoInMeasure_real_comp₂ (g := fun (_ : ℕ) (_ : Ω) ↦ (0:ℝ)) hm (fun _ ↦ aemeasurable_const) h
    (tendstoInMeasure_of_tendsto_ae (fun _ ↦ aestronglyMeasurable_const)
      (.of_forall fun _ ↦ tendsto_const_nhds)) (H := fun z : ℝ × ℝ ↦ c*z.1) (by fun_prop)

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}

/-- The bounded adapted source weights have the verified weighted QV limit
in probability on the original filtration. -/
theorem source_weighted_qv (hB : BrownianFiltration μ ℱ B) (j : J)
    (w : ℝ≥0 → Ω → ℝ) (hw : StronglyAdapted ℱ w) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ t ω, |w t ω| ≤ C) (T : ℝ≥0)
    (hc : ∀ ω, Continuous fun t ↦ w t ω) :
    TendstoInMeasure μ (weightedSum (B j) w T) atTop
      (fun ω ↦ ∫ t in Ioc 0 T, w t ω ∂MathFin.ItoIntegralL2.timeMeasure) := by
  have hm (t) : Measurable (w t) := (hw t).measurable.mono (ℱ.le t) le_rfl
  have hi := MathFin.memLp_pathIntegral_process (μ := μ) hm hc hC hb T
  have hsum (n) : MemLp (weightedSum (B j) w T n) 2 μ := by
    apply memLp_finsetSum
    intro k _
    have hinc : MemLp (fun ω ↦ (B j (unifPart T n (k+1)) ω-B j (unifPart T n k) ω)^2) 2 μ := by
      simpa using memLp_increment_sq_centered_two (hB.brownian j).toIsPreBrownianReal
        (unifPart T n k) (unifPart T n (k+1)) 0
    apply (hinc.const_mul C).mono' ((hm _).mul (((hB.measurable j _).sub (hB.measurable j _)).pow_const 2)).aestronglyMeasurable
    exact .of_forall fun ω ↦ by
      simp only [Real.norm_eq_abs,Pi.mul_apply,Pi.sub_apply,abs_mul,abs_pow,sq_abs]
      exact mul_le_mul_of_nonneg_right (hb _ ω) (sq_nonneg _)
  apply inMeasure_of_meanSquare (fun n ↦ (hsum n).sub hi)
  exact hB.tendsto_weighted_source_qv j (fun t ↦ (hw t).measurable) hC hb T
    (.of_forall fun ω ↦ (hc ω).continuousOn)

end
end MindFormal.ScalarExit
