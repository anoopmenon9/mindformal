import MindFormal.Tools.FiniteVariationQuadraticVariation
import MindFormal.Tools.WeightedSourceQuadraticVariation
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

/-! The one-dimensional constant-loading Itô route only needs source quadratic
variation plus a continuous finite-variation drift. It does not assume the
later general state-dependent reflected Itô theorem. -/
namespace MindFormal.ScalarExit
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open MathFin.QuadraticVariationL2 MathFin.ItoIntegralBrownian
open BrownianFiltration

def weightedSum {Ω : Type*} (X w : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range n, w (unifPart T n k) ω *
    (X (unifPart T n (k+1)) ω-X (unifPart T n k) ω)^2

theorem weightedSum_measurable {Ω : Type*} [MeasurableSpace Ω]
    (X w : ℝ≥0 → Ω → ℝ) (hX : ∀ t, Measurable (X t)) (hw : ∀ t, Measurable (w t))
    (T : ℝ≥0) (n : ℕ) : Measurable (weightedSum X w T n) := by
  unfold weightedSum
  fun_prop

/-- Explicit Cauchy--Schwarz bound for the finite-variation perturbation. -/
theorem weighted_perturbation_bound {Ω : Type*} (X A w : ℝ≥0 → Ω → ℝ)
    (T : ℝ≥0) (n : ℕ) (ω : Ω) {C : ℝ} (hw : ∀ t, |w t ω| ≤ C) :
    |weightedSum (X+A) w T n ω-weightedSum X w T n ω| ≤
      C*(quadraticSum A T n ω+2*Real.sqrt (quadraticSum X T n ω)*
        Real.sqrt (quadraticSum A T n ω)) := by
  let dx := fun k ↦ X (unifPart T n (k+1)) ω-X (unifPart T n k) ω
  let da := fun k ↦ A (unifPart T n (k+1)) ω-A (unifPart T n k) ω
  have hC : 0 ≤ C := (abs_nonneg _).trans (hw 0)
  have hcross : (∑ k ∈ Finset.range n, |dx k| * |da k|) ≤
      Real.sqrt (quadraticSum X T n ω)*Real.sqrt (quadraticSum A T n ω) := by
    simpa only [sq_abs, quadraticSum] using Real.sum_mul_le_sqrt_mul_sqrt (Finset.range n)
      (fun k ↦ |dx k|) (fun k ↦ |da k|)
  have he : weightedSum (X+A) w T n ω-weightedSum X w T n ω =
      ∑ k ∈ Finset.range n, w (unifPart T n k) ω * (da k^2+2*dx k*da k) := by
    simp only [weightedSum, ← Finset.sum_sub_distrib, Pi.add_apply]
    apply Finset.sum_congr rfl
    intro k _
    dsimp [dx,da]
    ring
  rw [he]
  calc
    _ ≤ ∑ k ∈ Finset.range n, C*(da k^2+2*(|dx k| * |da k|)) := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul]
      apply mul_le_mul (hw _) _ (abs_nonneg _) hC
      exact (abs_add_le _ _).trans (by simp only [abs_pow, sq_abs, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]; ring_nf; rfl)
    _ = C*(quadraticSum A T n ω+2*∑ k ∈ Finset.range n, |dx k| * |da k|) := by
      simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib, quadraticSum, da]
    _ ≤ _ := by
      simpa only [mul_assoc, add_comm] using mul_le_mul_of_nonneg_left (add_le_add_left
        (mul_le_mul_of_nonneg_left hcross (by norm_num : (0:ℝ) ≤ 2)) (quadraticSum A T n ω)) hC

/-- Any bounded weight retains its weighted quadratic-variation limit after a
continuous finite-variation perturbation. Its variation may depend on the path. -/
theorem weighted_qv_add_bv {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (X A w : ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (hX : ∀ t, Measurable (X t)) (hA : ∀ t, Measurable (A t))
    (hw : ∀ t, Measurable (w t)) {C : ℝ} (hC : ∀ t ω, |w t ω| ≤ C)
    (hc : ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ A t ω) (Set.Icc 0 T))
    (hb : ∀ᵐ ω ∂μ, BoundedVariationOn (fun t ↦ A t ω) (Set.Icc 0 T))
    {v W : Ω → ℝ} (hq : TendstoInMeasure μ (quadraticSum X T) atTop v)
    (hW : TendstoInMeasure μ (weightedSum X w T) atTop W) :
    TendstoInMeasure μ (weightedSum (X+A) w T) atTop W := by
  have hm : ∀ n, AEStronglyMeasurable (weightedSum (X+A) w T n) μ := fun n ↦
    (weightedSum_measurable _ _ (fun t ↦ (hX t).add (hA t)) hw T n).aestronglyMeasurable
  apply (exists_seq_tendstoInMeasure_atTop_iff hm).mpr
  intro ns hns
  obtain ⟨ks,hks,hk⟩ := (hW.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨js,hjs,hj⟩ := (hq.comp (hns.comp hks).tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨ks ∘ js, hks.comp hjs, ?_⟩
  filter_upwards [hk,hj,hc,hb] with ω hkω hjω hcω hbω
  have ha := (tendsto_qv_zero_of_continuous_bv T (fun t ↦ A t ω) hcω hbω).comp
    (hns.comp (hks.comp hjs)).tendsto_atTop
  have hbound := (ha.add ((hjω.sqrt.mul ha.sqrt).const_mul 2)).const_mul C
  simp only [Real.sqrt_zero,mul_zero,add_zero] at hbound
  have hdiff : Tendsto (fun n ↦ weightedSum (X+A) w T (ns (ks (js n))) ω-
      weightedSum X w T (ns (ks (js n))) ω) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n ↦ ?_) hbound
    simpa only [Real.norm_eq_abs, Function.comp_apply, quadraticSum, mul_assoc] using
      weighted_perturbation_bound X A w T (ns (ks (js n))) ω (fun t ↦ hC t ω)
  have htotal := hdiff.add (hkω.comp hjs.tendsto_atTop)
  simpa only [Function.comp_apply, sub_add_cancel, zero_add] using htotal

end
end MindFormal.ScalarExit
