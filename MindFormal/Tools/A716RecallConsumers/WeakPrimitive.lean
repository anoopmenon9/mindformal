/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/

import MindFormal.Tools.A716RecallConsumers.WeakClosed
import Mathlib.Analysis.SpecificLimits.Basic

/-! Local primitives for Lipschitz one-forms with symmetric derivative almost everywhere. -/

set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A716RecallConsumers
noncomputable section
open Set Filter Topology Metric MeasureTheory ContinuousLinearMap
open scoped Convolution NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem continuous_curveIntegrable_segment {ω : E → E →L[ℝ] ℝ}
    (hω : Continuous ω) (a b : E) : CurveIntegrable ω (.segment a b) := by
  rw [curveIntegrable_segment]
  exact ((hω.comp AffineMap.lineMap_continuous).clm_apply continuous_const).intervalIntegrable 0 1

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Uniform convergence of continuous one-forms gives convergence of
their normalized segment potentials, with an explicit integral bound. -/
theorem segment_potential_limit {ω : E → E →L[ℝ] ℝ}
    {ωn : ℕ → E → E →L[ℝ] ℝ} {ε : ℕ → ℝ}
    (hω : Continuous ω) (hn : ∀ n, Continuous (ωn n))
    (hbound : ∀ n z, ‖ωn n z - ω z‖ ≤ ε n)
    (hε : Tendsto ε atTop (𝓝 0)) (a b : E) :
    Tendsto (fun n ↦ ∫ᶜ z in .segment a b, ωn n z) atTop
      (𝓝 (∫ᶜ z in .segment a b, ω z)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero (g := fun n ↦ ε n * ‖b - a‖) (fun _ ↦ dist_nonneg)
  · intro n
    rw [dist_eq_norm, ← curveIntegral_fun_sub
      (continuous_curveIntegrable_segment (hn n) a b)
      (continuous_curveIntegrable_segment hω a b)]
    exact norm_curveIntegral_segment_le fun z _ ↦ hbound n z
  · simpa using hε.mul_const ‖b - a‖

/-- The missing local weak adapter. The primitive is constructed by
Lipschitz extension, mollification, symmetric smooth primitives and
uniform convergence of their derivatives. -/
theorem lipschitz_ball_primitive {ω : E → E →L[ℝ] ℝ} {K : ℝ≥0}
    {c : E} {R : ℝ} (hR : 0 < R) (hω : LipschitzOnWith K ω (ball c R))
    (hclosed : ∀ᵐ z ∂μ, z ∈ ball c R → ∀ u v,
      fderiv ℝ ω z u v = fderiv ℝ ω z v u) :
    ∃ f : E → ℝ, ∀ y ∈ ball c (R / 2), HasFDerivAt f (ω y) y := by
  obtain ⟨η, hη, heq⟩ := hω.extend_finite_dimension
  have hcη := extension_closed (μ := μ) isOpen_ball heq hclosed
  let r := R / 2
  have hr : 0 < r := half_pos hR
  let ε : ℕ → ℝ := fun n ↦ r / ((n : ℝ) + 1)
  have hεpos (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hεsmall (n : ℕ) : ε n ≤ r := by
    dsimp [ε]
    apply div_le_self hr.le
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    linarith
  have hε : Tendsto ε atTop (𝓝 0) := by
    simpa [ε, div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul r
  let φ (n : ℕ) : ContDiffBump (0 : E) :=
    ⟨ε n / 2, ε n, half_pos (hεpos n), half_lt_self (hεpos n)⟩
  let ηn (n : ℕ) : E → E →L[ℝ] ℝ := smoothForm (μ := μ) (φ n) η
  have hηn (n : ℕ) : ContDiff ℝ 1 (ηn n) :=
    smoothForm_contDiff (φ n) hη.continuous
  let δ (n : ℕ) : ℝ := ((lipschitzExtensionConstant (E →L[ℝ] ℝ) * K : ℝ≥0) : ℝ) * ε n
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa [δ] using hε.const_mul ((lipschitzExtensionConstant (E →L[ℝ] ℝ) * K : ℝ≥0) : ℝ)
  have hbound (n : ℕ) (z : E) : ‖ηn n z - η z‖ ≤ δ n := by
    simpa only [dist_eq_norm] using smoothForm_dist_le (μ := μ) hη (φ n) z
  have hunif : TendstoUniformly ηn η atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro e he
    filter_upwards [(tendsto_order.mp hδ).2 e he] with n hn z
    rw [dist_comm, dist_eq_norm]
    exact (hbound n z).trans_lt hn
  have hcontains (n : ℕ) {y : E} (hy : y ∈ ball c r) : ball y (φ n).rOut ⊆ ball c R := by
    intro z hz
    have hzy : dist z y < ε n := hz
    have hyc : dist y c < r := hy
    rw [mem_ball]
    have hh := dist_triangle z y c
    have hsmall := hεsmall n
    dsimp [r] at hyc hsmall
    linarith
  have hprim (n : ℕ) (y : E) (hy : y ∈ ball c r) :
      HasFDerivAt (fun b ↦ ∫ᶜ z in .segment c b, ηn n z) (ηn n y) y := by
    apply HasFDerivWithinAt.hasFDerivAt (s := ball c r) _ (isOpen_ball.mem_nhds hy)
    apply (convex_ball c r).hasFDerivWithinAt_curveIntegral_segment_of_hasFDerivWithinAt_symmetric
      (fun z _ ↦ ((hηn n).differentiable (by norm_num) z).hasFDerivAt.hasFDerivWithinAt)
      (fun z hz u _ v _ ↦ smoothForm_closed (μ := μ) hη (φ n) hcη z (hcontains n hz) u v)
      (mem_ball_self hr) hy
  refine ⟨fun b ↦ ∫ᶜ z in .segment c b, η z, fun y hy ↦ ?_⟩
  have hD := hasFDerivAt_of_tendstoUniformlyOn isOpen_ball hunif.tendstoUniformlyOn hprim
    (fun z _ ↦ segment_potential_limit hη.continuous (fun n ↦ (hηn n).continuous) hbound hδ c z) hy
  have hyR : y ∈ ball c R := ball_subset_ball (by linarith) hy
  rwa [← heq hyR] at hD

end
end MindFormal.A716RecallConsumers
