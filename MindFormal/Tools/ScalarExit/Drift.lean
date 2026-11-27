import MindFormal.Tools.ScalarExit.WeightedVariation
import MindFormal.Tools.ItoRiemannStieltjes
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.ScalarExit
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open MathFin.ItoIntegralBrownian
open MathFin.AdaptedDrift MathFin.ItoIntegralL2 MathFin.QuadraticVariationL2

/-- The bounded drift has finite variation on every finite time interval. -/
theorem drift_bv {Ω : Type*} (b : ℝ≥0 → Ω → ℝ)
    (hc : ∀ ω, Continuous fun t ↦ b t ω) {C : ℝ} (hb : ∀ t ω, |b t ω| ≤ C)
    (T : ℝ≥0) (ω : Ω) : BoundedVariationOn (fun t ↦ driftPath b t ω) (Icc 0 T) := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hb 0 ω)
  have hl : LipschitzWith C.toNNReal (fun t ↦ driftPath b t ω) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [Real.dist_eq,NNReal.dist_eq,Real.coe_toNNReal _ hC]
    rcases le_total t s with h | h
    · exact (abs_driftPath_sub_le hc hb h ω).trans_eq (by rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr h))])
    · rw [abs_sub_comm,abs_sub_comm (s:ℝ)]
      exact (abs_driftPath_sub_le hc hb h ω).trans_eq (by rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr h))])
  have hmono : MonotoneOn (fun t : ℝ≥0 ↦ (t:ℝ)) (Icc 0 T) := fun _ _ _ _ h ↦ h
  have hv := hmono.boundedVariationOn (C := (T:ℝ)) (fun t ht ↦ by simpa using ht.2)
  simpa only [Function.comp_def,Real.toNNReal_coe] using
    (hl.comp Real.lipschitzWith_toNNReal).comp_boundedVariationOn hv

/-- Drift adaptation in an arbitrary common filtration, obtained from the
same deterministic Riemann sums as the vendored natural-filtration version. -/
theorem drift_adapted {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (ℱ : Filtration ℝ≥0 mΩ) (b : ℝ≥0 → Ω → ℝ) (ha : StronglyAdapted ℱ b)
    (hc : ∀ ω, Continuous fun t ↦ b t ω) {C : ℝ} (hb : ∀ t ω, |b t ω| ≤ C) :
    StronglyAdapted ℱ (driftPath b) := by
  intro t
  have hm (n : ℕ) : StronglyMeasurable[ℱ t] (fun ω ↦ ∑ k ∈ Finset.range n,
      b (unifPart t n k) ω*((unifPart t n (k+1):ℝ)-unifPart t n k)) :=
    Finset.stronglyMeasurable_fun_sum _ fun k hk ↦
      ((ha _).mono (ℱ.mono (unifPart_le_T (Finset.mem_range.mp hk).le))).mul_const _
  let : MeasurableSpace Ω := ℱ t
  exact stronglyMeasurable_of_tendsto atTop hm (tendsto_pi_nhds.mpr fun ω ↦
    MathFin.tendsto_riemannSum_setIntegral (hc ω) (fun s ↦ hb s ω) t)

end
end MindFormal.ScalarExit
