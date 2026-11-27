/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Tools.CompanionBounds.Tracking
import MindTag

/-! The separately supplied stable linear tracking comparison, in mild
form. Its error is signed and is not identified with a reflected native
activity. The stochastic convolution uses the supplied original Brownian. -/

namespace MindFormal.CompanionBounds
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Unit → ℝ≥0 → Ω → ℝ}

/-- 05.2.5: the separately supplied stable linear comparison has the full
mean forcing bound and transient plus L/c lag estimate. -/
@[clause "05.2" 5]
theorem result_05_2_5 (hB : BrownianFiltration μ ℱ B)
    {c : ℝ} (hc : 0 < c) (σ : ℝ) (H : ℝ≥0)
    (e₀ eH : Ω → ℝ) (f : ℝ → Ω → ℝ)
    (h₀ : Integrable e₀ μ)
    (hf : Integrable (Function.uncurry (fun s ω ↦
      Real.exp (-c * ((H : ℝ) - s)) * f s ω))
        ((volume.restrict (Ioc (0 : ℝ) H)).prod μ))
    (hm : IntervalIntegrable (fun s ↦ ∫ ω, f s ω ∂μ) volume 0 H)
    (he : ∀ᵐ ω ∂μ, eH ω = Real.exp (-c * H) * e₀ ω +
      (∫ s in (0 : ℝ)..(H : ℝ), Real.exp (-c * ((H : ℝ) - s)) * f s ω) +
      trackingNoise c σ (B ()) H ω) :
    |∫ ω, eH ω ∂μ| ≤ Real.exp (-c * H) * |∫ ω, e₀ ω ∂μ| +
      ∫ s in (0 : ℝ)..(H : ℝ), Real.exp (-c * ((H : ℝ) - s)) * |∫ ω, f s ω ∂μ| ∧
    ∀ L : ℝ, (∀ᵐ s ∂volume, s ∈ Icc (0 : ℝ) H → |∫ ω, f s ω ∂μ| ≤ L) →
      |∫ ω, eH ω ∂μ| ≤ Real.exp (-c * H) * |∫ ω, e₀ ω ∂μ| +
        L / c * (1 - Real.exp (-c * H)) :=
  tracking_mean_bound hB hc σ H e₀ eH f h₀ hf hm he

/-- 05.2.6: the original innovation contribution has its exact transient
variance, in particular for deterministic forcing and constant noise. -/
@[clause "05.2" 6]
theorem result_05_2_6 (hB : BrownianFiltration μ ℱ B)
    {c : ℝ} (hc : 0 < c) (σ : ℝ) (H : ℝ≥0) :
    Integrable (trackingNoise c σ (B ()) H) μ ∧
      (∫ ω, trackingNoise c σ (B ()) H ω ∂μ) = 0 ∧
      Var[trackingNoise c σ (B ()) H; μ] =
        σ ^ 2 * (1 - Real.exp (-2 * c * H)) / (2 * c) :=
  tracking_noise_moments hB hc σ H

end
end MindFormal.CompanionBounds
