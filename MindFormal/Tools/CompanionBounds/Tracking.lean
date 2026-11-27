/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Tools.ReflectedOU.ProcessLaw
import MindFormal.Tools.A640Standards.MovingTarget
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Variance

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

/-- The innovation contribution to the solution of de=-ce dt+f dt+σ dB. -/
def trackingNoise (c σ : ℝ) (B : ℝ≥0 → Ω → ℝ) (H : ℝ≥0) (ω : Ω) : ℝ :=
  Real.exp (-c * H) * ReflectedOU.integralProcess c σ B H ω

/-- The original stochastic convolution has mean zero and its exact
innovation variance, including the transient. -/
theorem tracking_noise_moments (hB : BrownianFiltration μ ℱ B)
    {c : ℝ} (hc : 0 < c) (σ : ℝ) (H : ℝ≥0) :
    Integrable (trackingNoise c σ (B ()) H) μ ∧
      (∫ ω, trackingNoise c σ (B ()) H ω ∂μ) = 0 ∧
      Var[trackingNoise c σ (B ()) H; μ] =
        σ ^ 2 * (1 - Real.exp (-2 * c * H)) / (2 * c) := by
  unfold trackingNoise
  have hg := (ReflectedOU.integralProcess_gaussian hB hc.le σ).hasGaussianLaw_eval H
  refine ⟨hg.integrable.const_mul _, ?_, ?_⟩
  · rw [integral_const_mul, ReflectedOU.integralProcess_mean hB hc.le, mul_zero]
  · rw [variance_const_mul, ← covariance_self hg.aemeasurable,
      ReflectedOU.integralProcess_covariance hB hc σ, min_self,
      ReflectedOU.clock_scaled hc H.coe_nonneg, ReflectedOU.chi_sq hc H.coe_nonneg]

/-- First-moment lag for the supplied stable linear equation. The displayed
mild equation is the variation-of-constants form of that comparison, not a
postulated mean or lag bound. Product integrability is its Fubini condition. -/
theorem tracking_mean_bound (hB : BrownianFiltration μ ℱ B)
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
        L / c * (1 - Real.exp (-c * H)) := by
  change Integrable (fun p : ℝ × Ω ↦
    Real.exp (-c * ((H : ℝ) - p.1)) * f p.1 p.2) _ at hf
  have hn := tracking_noise_moments hB hc σ H
  have hi : Integrable (fun ω ↦ ∫ s in (0 : ℝ)..(H : ℝ),
      Real.exp (-c * ((H : ℝ) - s)) * f s ω) μ := by
    simpa only [intervalIntegral.integral_of_le H.coe_nonneg] using hf.integral_prod_right
  have hs := intervalIntegral_integral_swap (μ := μ) (a := (0 : ℝ)) (b := (H : ℝ))
    (f := fun s ω ↦ Real.exp (-c * ((H : ℝ) - s)) * f s ω) (by
      rw [uIoc_of_le H.coe_nonneg]
      change Integrable (fun p : ℝ × Ω ↦
        Real.exp (-c * ((H : ℝ) - p.1)) * f p.1 p.2) _
      exact hf)
  have hmean : (∫ ω, eH ω ∂μ) = Real.exp (-c * H) * (∫ ω, e₀ ω ∂μ) +
      ∫ s in (0 : ℝ)..(H : ℝ), Real.exp (-c * ((H : ℝ) - s)) * (∫ ω, f s ω ∂μ) := by
    have ha := integral_add ((h₀.const_mul (Real.exp (-c * H))).add hi) hn.1
    have hb := integral_add (h₀.const_mul (Real.exp (-c * H))) hi
    simp only [Pi.add_apply] at ha hb
    rw [integral_congr_ae he, ha, hb, integral_const_mul, hn.2.1, add_zero, ← hs]
    simp_rw [integral_const_mul]
  have hb : |∫ s in (0 : ℝ)..(H : ℝ),
      Real.exp (-c * ((H : ℝ) - s)) * (∫ ω, f s ω ∂μ)| ≤
      ∫ s in (0 : ℝ)..(H : ℝ),
        Real.exp (-c * ((H : ℝ) - s)) * |∫ ω, f s ω ∂μ| := by
    simpa only [abs_mul, abs_of_pos (Real.exp_pos _)] using
      intervalIntegral.abs_integral_le_integral_abs (f := fun s ↦
        Real.exp (-c * ((H : ℝ) - s)) * (∫ ω, f s ω ∂μ)) H.coe_nonneg
  constructor
  · rw [hmean]
    have hh := abs_add_le (Real.exp (-c * H) * (∫ ω, e₀ ω ∂μ))
      (∫ s in (0 : ℝ)..(H : ℝ), Real.exp (-c * ((H : ℝ) - s)) * (∫ ω, f s ω ∂μ))
    rw [abs_mul, abs_of_pos (Real.exp_pos _)] at hh
    linarith
  · intro L hL
    have hh := A640Standards.MovingTarget.weighted_bound hc H.coe_nonneg _ hm hL
    rw [abs_mul, abs_of_pos hc] at hh
    have hh' := (le_div_iff₀ hc).mpr (by simpa only [mul_comm c] using hh)
    rw [hmean]
    have ha := abs_add_le (Real.exp (-c * H) * (∫ ω, e₀ ω ∂μ))
      (∫ s in (0 : ℝ)..(H : ℝ), Real.exp (-c * ((H : ℝ) - s)) * (∫ ω, f s ω ∂μ))
    rw [abs_mul, abs_of_pos (Real.exp_pos _)] at ha
    calc
      _ ≤ Real.exp (-c * H) * |∫ ω, e₀ ω ∂μ| +
          L * (1 - Real.exp (-c * H)) / c := by linarith
      _ = _ := by ring

end
end MindFormal.CompanionBounds
