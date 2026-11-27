import MindFormal.Tools.GroupsWorld.RowBand
import MindFormal.Tools.ItoRiemannStieltjes
import Mathlib.Analysis.Normed.Group.Tannery
set_option linter.style.header false

/-! Bounded predictable multiplication and its elementary approximation
converge in the full original Hilbert row norm. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
open ItoFiltration

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ}

theorem mapRow_tendsto (T : ℝ≥0)
    (L : ℕ → Lp ℝ 2 (predMeasure ℱ μ T) →L[ℝ] Lp ℝ 2 (predMeasure ℱ μ T))
    (K : Lp ℝ 2 (predMeasure ℱ μ T) →L[ℝ] Lp ℝ 2 (predMeasure ℱ μ T))
    (f : OriginalRow ℱ μ T J) (D : ℝ)
    (hconv : ∀ j, Tendsto (fun n ↦ L n (f j)) atTop (𝓝 (K (f j))))
    (hbound : ∀ n j, ‖L n (f j) - K (f j)‖ ≤ D * ‖f j‖) :
    Tendsto (fun n ↦ mapRow T (L n) f) atTop (𝓝 (mapRow T K f)) := by
  have hs := tendsto_tsum_of_dominated_convergence
    ((originalRow_summable T f).mul_left (D ^ 2))
    (fun j ↦ by
      simpa only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] using
        ((hconv j).sub_const (K (f j))).norm.pow 2)
    (Filter.Eventually.of_forall fun n j ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      calc
        _ ≤ (D * ‖f j‖) ^ 2 := (sq_le_sq₀ (norm_nonneg _)
          ((norm_nonneg _).trans (hbound n j))).mpr (hbound n j)
        _ = D ^ 2 * ‖f j‖ ^ 2 := mul_pow _ _ _)
  have he (n : ℕ) : ‖mapRow T (L n) f - mapRow T K f‖ ^ 2 =
      ∑' j, ‖L n (f j) - K (f j)‖ ^ 2 := by
    rw [originalRow_norm_sq]
    rfl
  have hsq : Tendsto (fun n ↦ ‖mapRow T (L n) f - mapRow T K f‖ ^ 2) atTop (𝓝 0) := by
    simpa only [he, tsum_zero] using hs
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using hsq.sqrt

def rowWeight (T : ℝ≥0) (w : ℝ≥0 → Ω → ℝ) (hw : IsStronglyPredictable ℱ w)
    {C : ℝ} (hC : ∀ t ω, |w t ω| ≤ C) (f : OriginalRow ℱ μ T J) :
    OriginalRow ℱ μ T J := mapRow T (mulWeight T w hw hC) f

def rowStep (T : ℝ≥0) (w : ℝ≥0 → Ω → ℝ) (hw : StronglyAdapted ℱ w)
    {C : ℝ} (hC : ∀ t ω, |w t ω| ≤ C) (f : OriginalRow ℱ μ T J) (n : ℕ) :
    OriginalRow ℱ μ T J := mapRow T (stepMul T w hw hC n) f

theorem stepMul_norm_le (T : ℝ≥0) (w : ℝ≥0 → Ω → ℝ) (hw : StronglyAdapted ℱ w)
    {C : ℝ} (hC : ∀ t ω, |w t ω| ≤ C) (f : Lp ℝ 2 (predMeasure ℱ μ T)) (n : ℕ) :
    ‖stepMul T w hw hC n f‖ ≤ C * ‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [coeFn_stepMul T w hw hC n f] with z hz
  rw [hz, norm_mul]
  exact mul_le_mul_of_nonneg_right
    ((Real.norm_eq_abs _).trans_le (abs_stepWeight_le T hC n z)) (norm_nonneg _)

theorem mulWeight_norm_le (T : ℝ≥0) (w : ℝ≥0 → Ω → ℝ) (hw : IsStronglyPredictable ℱ w)
    {C : ℝ} (hC : ∀ t ω, |w t ω| ≤ C) (f : Lp ℝ 2 (predMeasure ℱ μ T)) :
    ‖mulWeight T w hw hC f‖ ≤ C * ‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [coeFn_mulWeight T w hw hC f] with z hz
  rw [hz, norm_mul]
  exact mul_le_mul_of_nonneg_right
    ((Real.norm_eq_abs _).trans_le (hC z.1 z.2)) (norm_nonneg _)

theorem rowStep_tendsto [IsFiniteMeasure μ] (T : ℝ≥0) (w : ℝ≥0 → Ω → ℝ)
    (hw : IsStronglyPredictable ℱ w) {C : ℝ} (hC : ∀ t ω, |w t ω| ≤ C)
    (hc : ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ w t ω) (Set.Icc 0 T))
    (f : OriginalRow ℱ μ T J) :
    Tendsto (rowStep T w hw.stronglyAdapted hC f) atTop (𝓝 (rowWeight T w hw hC f)) := by
  apply mapRow_tendsto T _ _ f (2 * C)
  · intro j
    exact tendsto_stepMul T w hw hC hc (f j)
  · intro n j
    calc
      _ ≤ ‖stepMul T w hw.stronglyAdapted hC n (f j)‖ + ‖mulWeight T w hw hC (f j)‖ :=
        norm_sub_le _ _
      _ ≤ C * ‖f j‖ + C * ‖f j‖ := add_le_add
        (stepMul_norm_le T w hw.stronglyAdapted hC (f j) n)
        (mulWeight_norm_le T w hw hC (f j))
      _ = _ := by ring

end
end MindFormal.GroupsWorld
