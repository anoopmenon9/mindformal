/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import MindFormal.Tools.A699Shared.LocalExact

/-! Local smoothing of Lipschitz one-forms with almost-everywhere symmetric derivative. -/

set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A716RecallConsumers
noncomputable section
open Set Filter Topology Metric MeasureTheory ContinuousLinearMap
open scoped Convolution NNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {μ : Measure E} [μ.IsAddHaarMeasure]

def smoothForm (φ : ContDiffBump (0 : E)) (ω : E → F) : E → F :=
  φ.normed μ ⋆[lsmul ℝ ℝ, μ] ω

/-- Rademacher and a dominated Lipschitz difference quotient differentiate
the mollification. No derivative/expectation interchange is assumed. -/
theorem smoothForm_derivative {K : ℝ≥0} {ω : E → F}
    (hω : LipschitzWith K ω) (φ : ContDiffBump (0 : E)) (x : E) :
    Integrable (fun t ↦ φ.normed μ t • fderiv ℝ ω (x - t)) μ ∧
      HasFDerivAt (smoothForm (μ := μ) φ ω)
        (∫ t, φ.normed μ t • fderiv ℝ ω (x - t) ∂μ) x := by
  have hm : AEStronglyMeasurable (φ.normed μ) μ := φ.continuous_normed.aestronglyMeasurable
  have hd : ∀ᵐ t ∂μ, DifferentiableAt ℝ ω (x - t) :=
    (μ.measurePreserving_sub_left x).quasiMeasurePreserving.ae
    (hω.ae_differentiableAt (μ := μ))
  apply hasFDerivAt_integral_of_dominated_loc_of_lip'
    (s := univ) (bound := fun t ↦ ‖φ.normed μ t‖ * (K : ℝ)) (by simp)
  · intro z _
    exact hm.convolution_integrand_snd (lsmul ℝ ℝ) hω.continuous.aestronglyMeasurable z
  · exact (φ.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ)
      φ.continuous_normed hω.continuous.locallyIntegrable x).integrable
  · exact hm.convolution_integrand_snd (lsmul ℝ ℝ)
      (measurable_fderiv ℝ ω).aestronglyMeasurable x
  · filter_upwards with t z _
    simp only [lsmul_apply]
    rw [← smul_sub, norm_smul]
    have hh := hω.norm_sub_le (z - t) (x - t)
    simp only [sub_sub_sub_cancel_right] at hh
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hh (norm_nonneg _)
  · exact (φ.continuous_normed.norm.integrable_of_hasCompactSupport
      φ.hasCompactSupport_normed.norm).mul_const K
  · filter_upwards [hd] with t ht
    have h := (ht.hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub_const t)).const_smul (φ.normed μ t)
    convert h using 1 <;> ext z <;> simp [lsmul_apply, Function.comp_def]

theorem smoothForm_contDiff (φ : ContDiffBump (0 : E)) {ω : E → F}
    (hω : Continuous ω) : ContDiff ℝ 1 (smoothForm (μ := μ) φ ω) :=
  φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed hω.locallyIntegrable

theorem smoothForm_dist_le {K : ℝ≥0} {ω : E → F} (hω : LipschitzWith K ω)
    (φ : ContDiffBump (0 : E)) (x : E) :
    dist (smoothForm (μ := μ) φ ω x) (ω x) ≤ (K : ℝ) * φ.rOut := by
  apply φ.dist_normed_convolution_le hω.continuous.aestronglyMeasurable
  intro y hy
  exact (hω.dist_le_mul y x).trans (mul_le_mul_of_nonneg_left hy.le K.coe_nonneg)

end
end MindFormal.A716RecallConsumers
