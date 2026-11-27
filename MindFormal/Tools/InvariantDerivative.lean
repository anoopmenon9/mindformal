import MindFormal.Tools.VaryingProbability
import MindFormal.Tools.KernelResponse
set_option linter.style.header false

namespace MindFormal.VaryingProbability
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology MinorizedInvariant

variable {X : Type*} [MeasurableSpace X]

/-- A derivative of the selected measure on every bounded measurable
read. This is the entry's differentiable-component hold, not the product
rule or the differentiated invariant equation. -/
def DifferentiatesReads (π : ℝ → Measure X) (D : (X → ℝ) → ℝ) (a : ℝ) : Prop :=
  ∀ (f : X → ℝ), Measurable f → (∃ C, ∀ x, ‖f x‖ ≤ C) →
    HasDerivAt (fun t ↦ ∫ x, f x ∂π t) (D f) a

/-- Differentiability of the stationary component supplies convergence
against every bounded measurable test; no convergence premise is added. -/
theorem differentiatesReads_tendsto {π : ℝ → Measure X} {D : (X → ℝ) → ℝ} {a : ℝ}
    (hd : DifferentiatesReads π D a) : ReadsTendsto π (π a) (𝓝[≠] a) := by
  intro f hf bf
  exact (hd f hf bf).continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-- Product rule for a changing bounded read and a differentiable selected
probability measure, on any measurable state space. The cross term is
controlled by uniform differentiation and bounded-read convergence. -/
theorem integral_derivative (π : ℝ → Measure X) [∀ t, IsProbabilityMeasure (π t)]
    (D : (X → ℝ) → ℝ) (a : ℝ) (hd : DifferentiatesReads π D a)
    (F : ℝ → X → ℝ) (hF : ∀ t, Measurable (F t))
    (C : ℝ → ℝ) (bF : ∀ t x, ‖F t x‖ ≤ C t)
    (dF : X → ℝ) (hdF : Measurable dF) {B : ℝ} (bdF : ∀ x, ‖dF x‖ ≤ B)
    (hu : TendstoUniformly (fun t x ↦ (F t x - F a x) / (t - a)) dF (𝓝[≠] a)) :
    HasDerivAt (fun t ↦ ∫ x, F t x ∂π t) (D (F a) + ∫ x, dF x ∂π a) a := by
  have hs := integral_tendsto_uniform π (π a) (differentiatesReads_tendsto hd)
    (fun t ↦ ((hF t).sub (hF a)).div_const (t-a)) hdF bdF hu
  have hp := hasDerivAt_iff_tendsto_slope.mp (hd (F a) (hF a) ⟨C a, bF a⟩)
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply (hp.add hs).congr'
  apply Eventually.of_forall
  intro t
  change (t-a)⁻¹ * ((∫ x, F a x ∂π t) - ∫ x, F a x ∂π a) +
    (∫ x, (F t x - F a x) / (t-a) ∂π t) =
      (t-a)⁻¹ * ((∫ x, F t x ∂π t) - ∫ x, F a x ∂π a)
  rw [integral_div, integral_sub (bounded_integrable (π t) (hF t) (bF t))
    (bounded_integrable (π t) (hF a) (bF a))]
  ring

/-- Differentiating invariance retains redistribution of future states:
D f - D(K f) = pi(dK f). No Poisson solution, finite state restriction or
assumed differentiated invariant equation is used. -/
theorem invariant_derivative (κ : ℝ → Kernel X X) [∀ t, IsMarkovKernel (κ t)]
    (π : ℝ → Measure X) [∀ t, IsProbabilityMeasure (π t)]
    (D : (X → ℝ) → ℝ) (a : ℝ) (hd : DifferentiatesReads π D a)
    (invariant : ∀ᶠ t in 𝓝 a, κ t ∘ₘ π t = π t)
    (f : X → ℝ) (hf : Measurable f) {C : ℝ} (bf : ∀ x, ‖f x‖ ≤ C)
    (dKf : X → ℝ) (hm : Measurable dKf) {B : ℝ} (bm : ∀ x, ‖dKf x‖ ≤ B)
    (hu : TendstoUniformly
      (fun t x ↦ ((∫ y, f y ∂κ t x) - ∫ y, f y ∂κ a x) / (t - a)) dKf (𝓝[≠] a)) :
    D f - D (fun x ↦ ∫ y, f y ∂κ a x) = ∫ x, dKf x ∂π a := by
  have hk (t) : Measurable (fun x ↦ ∫ y, f y ∂κ t x) :=
    hf.stronglyMeasurable.integral_kernel.measurable
  have bk (t) (x) : ‖∫ y, f y ∂κ t x‖ ≤ C := by
    simpa [measureReal_def] using
      norm_integral_le_of_norm_le_const (μ := κ t x) (Eventually.of_forall bf)
  have hprod := integral_derivative π D a hd _ hk (fun _ ↦ C) bk dKf hm bm hu
  have he : (fun t ↦ ∫ x, f x ∂π t) =ᶠ[𝓝 a]
      fun t ↦ ∫ x, (∫ y, f y ∂κ t x) ∂π t := by
    filter_upwards [invariant] with t ht
    rw [← KernelPoisson.integral_comp (κ t) (π t) hf bf, ht]
  have eq := (hd f hf ⟨C,bf⟩).unique (hprod.congr_of_eventuallyEq he)
  linarith

/-- A differentiable probability selection has zero derivative on the
constant one read, proved from normalization. -/
theorem derivative_one (π : ℝ → Measure X) [∀ t, IsProbabilityMeasure (π t)]
    (D : (X → ℝ) → ℝ) (a : ℝ) (hd : DifferentiatesReads π D a) : D (fun _ ↦ 1) = 0 := by
  have h := hd (fun _ ↦ 1) measurable_const ⟨1, fun _ ↦ by norm_num⟩
  simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at h
  exact h.unique (hasDerivAt_const a 1)

end
end MindFormal.VaryingProbability
