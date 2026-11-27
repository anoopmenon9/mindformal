import MindFormal.Chapters.Ch06.OUClockGeometry
import MindFormal.Tools.BrownianData
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

/-- 02.20 RP2 / SE1 SE4: endpoint variance of the free constant-noise OU
Gaussian representation. Positive rate is required by the following proofs. -/
def ouVariance (ν σ t : ℝ) : ℝ := σ^2*(1-Real.exp (-2*ν*t))/(2*ν)

/-- 02.20 RP2 / SE1 SE4: exact variance algebra for any real rate, any
constant noise size and real elapsed time. Scaling a Brownian endpoint at
clock v(t) by sigma*exp(-nu*t) gives precisely the displayed OU variance. -/
theorem ouVariance_clock (ν σ t : ℝ) :
    (σ*Real.exp (-ν*t))^2*ouClock ν t = ouVariance ν σ t := by
  have hs : Real.exp (-ν*t)^2 = Real.exp (-2*ν*t) := by
    rw [pow_two,← Real.exp_add]
    congr 1
    ring
  have hp : Real.exp (-2*ν*t)*Real.exp (2*ν*t) = 1 := by
    rw [← Real.exp_add,show -2*ν*t+2*ν*t = 0 by ring,Real.exp_zero]
  calc
    _ = σ^2*(Real.exp (-ν*t)^2*Real.exp (2*ν*t)-Real.exp (-ν*t)^2)/(2*ν) := by
      unfold ouClock
      ring
    _ = ouVariance ν σ t := by rw [hs,hp]; rfl

/-- 02.20 RP2 / SE1 SE4: at positive rate and nonnegative elapsed time,
the constant-noise endpoint variance is nonnegative, including zero noise
or time. This follows from its exact Brownian-clock product, not an assumed
variance identity for an arbitrary solved process. -/
theorem ouVariance_nonneg {ν t : ℝ} (hν : 0 < ν) (ht : 0 ≤ t) (σ : ℝ) :
    0 ≤ ouVariance ν σ t := by
  rw [← ouVariance_clock ν σ t]
  exact mul_nonneg (sq_nonneg _) (ouClock_nonneg hν ht)

/-- 02.20 RP2 / SE1 SE4: the explicit Gaussian time-change representation.
This definition is not an identification with the earlier same-innovation
integral-equation solver; that stochastic integrating-factor step is open. -/
def ouGaussianPath {Ω : Type*} (ν σ target start : ℝ) (B : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (z : Ω) : ℝ :=
  referenceActivity ν target start t +
    (σ*Real.exp (-ν*t))*B (ouClock ν t).toNNReal z

/-- 02.20 RP2 / SE1 SE4: exact Gaussian endpoint of the EXPLICIT time-change
representation. For supplied Brownian B, positive rate, any constant noise,
target/start and nonnegative time, ouGaussianPath has mean
target+(start-target)exp(-nu*t) and variance sigma^2(1-exp(-2nu*t))/(2nu).
This is derived from Brownian evaluation and Gaussian affine pushforward;
identification with the earlier integral-equation solver is not asserted. -/
theorem ouGaussianPath_endpoint {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B μ) {ν : ℝ} (hν : 0 < ν)
    (σ target start : ℝ) (t : ℝ≥0) :
    HasLaw (ouGaussianPath ν σ target start B t)
      (gaussianReal (referenceActivity ν target start t)
        ⟨ouVariance ν σ t,ouVariance_nonneg hν t.coe_nonneg σ⟩) μ := by
  have hg := gaussianReal_const_add
    (gaussianReal_const_mul (hB.hasLaw_eval (ouClock ν t).toNNReal)
      (σ*Real.exp (-ν*t))) (referenceActivity ν target start t)
  have hv : (NNReal.mk ((σ*Real.exp (-ν*t))^2) (sq_nonneg _)) *
      (ouClock ν t).toNNReal = ⟨ouVariance ν σ t,ouVariance_nonneg hν t.coe_nonneg σ⟩ := by
    apply NNReal.eq
    change (σ*Real.exp (-ν*t))^2 * ((ouClock ν t).toNNReal : ℝ) = _
    rw [Real.coe_toNNReal _ (ouClock_nonneg hν t.coe_nonneg)]
    exact ouVariance_clock ν σ t
  change HasLaw (fun z ↦ referenceActivity ν target start t +
    (σ*Real.exp (-ν*t))*B (ouClock ν t).toNNReal z) _ μ
  simpa only [mul_zero,zero_add,hv] using hg

/-- 02.20 RP2 / SE1 SE4: the explicit Gaussian representation starts at
the declared start AE. Supplied Brownian data suffice; no positivity of
rate/noise/target/start is needed for this initial-time statement. -/
theorem ouGaussianPath_initial {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B μ) (ν σ target start : ℝ) :
    ouGaussianPath ν σ target start B 0 =ᵐ[μ] fun _ ↦ start := by
  filter_upwards [hB.eval_zero_ae_eq_zero] with z hz
  simp [ouGaussianPath,referenceActivity,ouClock,hz]

/-- SE1 SE19: the Gaussian representation hits a level at time t exactly
when its supplied Brownian path exceeds the CURVED clock boundary there.
Rate/noise are positive, elapsed time nonnegative, target/start/level real.
No Gaussian or passage-probability assumption is required for this identity. -/
theorem ouGaussianPath_threshold {Ω : Type*} {ν σ : ℝ} (hν : 0 < ν) (hσ : 0 < σ)
    (target start level : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (z : Ω) :
    level ≤ ouGaussianPath ν σ target start B t z ↔
      ouBoundary ν σ target start level (ouClock ν t) ≤ B (ouClock ν t).toNNReal z := by
  have he : ouGaussianPath ν σ target start B t z =
      target+(start-target+σ*B (ouClock ν t).toNNReal z)*Real.exp (-ν*t) := by
    unfold ouGaussianPath referenceActivity
    ring
  rw [he]
  exact ou_free_threshold_iff hν hσ target start level t _

end
end MindFormal
