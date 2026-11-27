/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/

import MindFormal.Tools.A716RecallConsumers.WeakSmoothing

/-! Symmetry survives local mollification of a Lipschitz one-form. -/

set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A716RecallConsumers
noncomputable section
open Set Filter Topology Metric MeasureTheory ContinuousLinearMap
open scoped Convolution NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

theorem smoothForm_closed {K : ℝ≥0} {ω : E → E →L[ℝ] ℝ}
    (hω : LipschitzWith K ω) (φ : ContDiffBump (0 : E)) {U : Set E}
    (hclosed : ∀ᵐ z ∂μ, z ∈ U → ∀ u v,
      fderiv ℝ ω z u v = fderiv ℝ ω z v u)
    (x : E) (hball : ball x φ.rOut ⊆ U) :
    ∀ u v, fderiv ℝ (smoothForm (μ := μ) φ ω) x u v =
      fderiv ℝ (smoothForm (μ := μ) φ ω) x v u := by
  obtain ⟨hI, hD⟩ := smoothForm_derivative (μ := μ) hω φ x
  have ha := (μ.measurePreserving_sub_left x).quasiMeasurePreserving.ae hclosed
  intro u v
  rw [hD.fderiv, integral_apply hI u, integral_apply hI v,
    integral_apply (hI.apply_continuousLinearMap u) v,
    integral_apply (hI.apply_continuousLinearMap v) u]
  apply integral_congr_ae
  filter_upwards [ha] with t ht
  by_cases hφ : φ.normed μ t = 0
  · simp [hφ]
  · have htmem : t ∈ ball (0 : E) φ.rOut := by
      rw [← φ.support_normed_eq (μ := μ)]
      exact hφ
    have hxmem : x - t ∈ ball x φ.rOut := by
      rw [mem_ball, dist_eq_norm, show (x - t) - x = -t by abel, norm_neg]
      simpa only [mem_ball, dist_eq_norm, sub_zero] using htmem
    simpa only [smul_apply, smul_eq_mul] using
      congrArg (fun q : ℝ ↦ φ.normed μ t * q) (ht (hball hxmem) u v)

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- A Lipschitz extension agrees with the original one-form and its
derivative throughout the original open set. -/
theorem extension_closed {ω η : E → E →L[ℝ] ℝ} {U : Set E}
    (hU : IsOpen U) (heq : EqOn ω η U)
    (hclosed : ∀ᵐ z ∂μ, z ∈ U → ∀ u v,
      fderiv ℝ ω z u v = fderiv ℝ ω z v u) :
    ∀ᵐ z ∂μ, z ∈ U → ∀ u v,
      fderiv ℝ η z u v = fderiv ℝ η z v u := by
  filter_upwards [hclosed] with z hz hzu u v
  have he : ω =ᶠ[𝓝 z] η := by
    filter_upwards [hU.mem_nhds hzu] with y hy using heq hy
  rw [← he.fderiv_eq]
  exact hz hzu u v

end
end MindFormal.A716RecallConsumers
