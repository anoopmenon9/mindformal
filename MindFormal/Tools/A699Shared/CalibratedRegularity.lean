import MindFormal.Tools.A699Shared.CalibratedLength
import MindFormal.Tools.A699Shared.CalibratedMismatch
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.MetricSpace.Lipschitz
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set Filter Topology

/-- Positive locally Lipschitz variance gives a locally Lipschitz square
root. The proof constructs the local square-root neighborhood at each
strictly positive value; no differentiability of the variance is needed. -/
theorem locallyLipschitz_sqrt_positive {E : Type*} [PseudoEMetricSpace E]
    {f : E → ℝ} (hf : LocallyLipschitz f) (hp : ∀ x, 0 < f x) :
    LocallyLipschitz (fun x ↦ Real.sqrt (f x)) := by
  intro x
  obtain ⟨K, S, hS, hK⟩ := hf x
  obtain ⟨L, T, hT, hL⟩ := (Real.contDiffAt_sqrt (hp x).ne' :
    ContDiffAt ℝ 1 Real.sqrt (f x)).exists_lipschitzOnWith
  exact ⟨L * K, S ∩ f ⁻¹' T, inter_mem hS (hf.continuous.continuousAt hT),
    hL.comp (hK.mono inter_subset_left) (fun _ h ↦ h.2)⟩

/-- An everywhere defined off-physical extension of the printed loading.
Only the arguments of the coefficient are extended; no physical state is
projected or bounded. On nonnegative target/activity it is the exact RC7 rule. -/
def calibratedAmplitudeExtension (ν χ α : ℝ) (z : ℝ × ℝ) : ℝ :=
  Real.sqrt (calibratedVariance ν χ (max z.1 0) (min (max z.2 0) α))

theorem calibratedAmplitudeExtension_eq {ν χ α T x : ℝ} (hT : 0 ≤ T) (hx : 0 ≤ x) :
    calibratedAmplitudeExtension ν χ α (T, x) = calibratedAmplitude ν χ α T x := by
  simp only [calibratedAmplitudeExtension, calibratedAmplitude, max_eq_left hT, max_eq_left hx]

theorem calibratedAmplitudeExtension_locallyLipschitz {ν χ α : ℝ}
    (hν : 0 ≤ ν) (hα : 0 ≤ α) (hχ : Real.sqrt (2 * ν) * α < χ) :
    LocallyLipschitz (calibratedAmplitudeExtension ν χ α) := by
  have hp : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ calibratedVariance ν χ z.1 z.2) := by
    unfold calibratedVariance
    fun_prop
  have ht : LocallyLipschitz (fun z : ℝ × ℝ ↦ max z.1 0) :=
    ((LipschitzWith.prod_fst).locallyLipschitz).max_const 0
  have hx : LocallyLipschitz (fun z : ℝ × ℝ ↦ min (max z.2 0) α) :=
    (((LipschitzWith.prod_snd).locallyLipschitz).max_const 0).min_const α
  apply locallyLipschitz_sqrt_positive (hp.locallyLipschitz.comp (ht.prodMk hx))
  intro z
  exact (calibrated_margin hν hα hχ).2.trans_le
    (calibrated_variance_bounds (χ := χ) hν hα (le_max_right z.1 0) le_rfl
      (le_max_right z.2 0)).1

/-- Composition with the native target and activity reads preserves the
printed local regularity requirement. Consumers instantiate the complete
normalized pool, not an independently supplied transformed drift. -/
theorem calibrated_loading_local {E : Type*} [PseudoEMetricSpace E]
    {T X : E → ℝ} (hT : LocallyLipschitz T) (hX : LocallyLipschitz X)
    {ν χ α : ℝ} (hν : 0 ≤ ν) (hα : 0 ≤ α)
    (hχ : Real.sqrt (2 * ν) * α < χ) :
    LocallyLipschitz (fun s ↦ calibratedAmplitudeExtension ν χ α (T s, X s)) :=
  (calibratedAmplitudeExtension_locallyLipschitz hν hα hχ).comp (hT.prodMk hX)

/-- The fixed chart charges an arbitrary entering-state discrepancy,
including a nominal value above awareness after taking its minimum with α. -/
theorem calibrated_transform_distance {ν χ α T x y : ℝ}
    (hν : 0 < ν) (hα : 0 ≤ α) (hχ : Real.sqrt (2 * ν) * α < χ)
    (hT : 0 ≤ T) (hx : x ∈ Icc 0 α) (hy : y ∈ Icc 0 α) :
    |calibratedTransform ν χ T x - calibratedTransform ν χ T y| ≤
      |x - y| / calibratedMarginRoot ν χ α := by
  have hder (z : ℝ) (hz : z ∈ Icc 0 α) :=
    hasDerivAt_calibratedTransform hν (calibrated_margin hν.le hα hχ).1
      (calibrated_variance_pos hν.le hα hχ hT hz)
  have hbound (z : ℝ) (hz : z ∈ Icc 0 α) :
      ‖1 / Real.sqrt (calibratedVariance ν χ T z)‖ ≤ 1 / calibratedMarginRoot ν χ α := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    apply one_div_le_one_div_of_le
      (Real.sqrt_pos.2 (calibrated_margin hν.le hα hχ).2)
    apply Real.sqrt_le_sqrt
    have hh := (calibrated_variance_bounds (χ := χ) hν.le hα hT le_rfl hz.1).1
    simpa only [min_eq_left hz.2] using hh
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz ↦ (hder z hz).hasDerivWithinAt) hbound (convex_Icc 0 α) hy hx
  simpa only [Real.norm_eq_abs, one_div_mul_eq_div] using hh

end
end MindFormal.A699Shared
