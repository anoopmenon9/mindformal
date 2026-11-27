import MindFormal.Tools.KernelResponse
import MindFormal.Tools.VaryingProbability
set_option linter.style.header false

namespace MindFormal.KernelPoisson
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open MinorizedInvariant VaryingProbability
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

/-- OM1.4 on the complete measurable state. Positive baseline block
minorization constructs H. The entry's norm derivatives are stated as
uniform limits of the G, w and kernel-on-H difference quotients; bounded
measurable derivative reads and convergence of the selected stationary
measures against bounded reads justify passing the limit through pi'.
No stationary-measure derivative or response formula is assumed. -/
theorem freeRatio_derivative (κ : ℝ → Kernel X X) [∀ t, IsMarkovKernel (κ t)]
    (π : ℝ → Measure X) [∀ t, IsProbabilityMeasure (π t)]
    (a : ℝ) (invariantAt : κ a ∘ₘ π a = π a)
    (invariantNear : ∀ᶠ t in 𝓝[≠] a, κ t ∘ₘ π t = π t)
    (ν : Measure X) [IsProbabilityMeasure ν] (ε : ℝ≥0∞)
    (hε : ε ≤ 1) (positiveε : ε ≠ 0) (m : ℕ) (hm : 0 < m)
    (minor : ∀ x, ε • ν ≤ power (κ a) m x)
    (G w : ℝ → X → ℝ) (hG : ∀ t, Measurable (G t)) (hw : ∀ t, Measurable (w t))
    (CG Cw : ℝ → ℝ) (bG : ∀ t x, ‖G t x‖ ≤ CG t) (bw : ∀ t x, ‖w t x‖ ≤ Cw t)
    (positiveAt : 0 < ∫ x, w a x ∂π a)
    (positiveNear : ∀ᶠ t in 𝓝[≠] a, 0 < ∫ x, w t x ∂π t)
    (converges : ReadsTendsto π (π a) (𝓝[≠] a))
    (dG dw dKH : X → ℝ) (hdG : Measurable dG) (hdw : Measurable dw)
    (hdKH : Measurable dKH) (DG Dw DK : ℝ)
    (bdG : ∀ x, ‖dG x‖ ≤ DG) (bdw : ∀ x, ‖dw x‖ ≤ Dw) (bdKH : ∀ x, ‖dKH x‖ ≤ DK)
    (derG : TendstoUniformly (fun t x ↦ (G t x - G a x) / (t - a)) dG (𝓝[≠] a))
    (derw : TendstoUniformly (fun t x ↦ (w t x - w a x) / (t - a)) dw (𝓝[≠] a))
    (derK : let H := solution (κ a) (fun x ↦ G a x - freeRatio (π a) (G a) (w a) * w a x)
      TendstoUniformly (fun t x ↦ ((∫ y, H y ∂κ t x) - ∫ y, H y ∂κ a x) / (t - a))
        dKH (𝓝[≠] a)) :
    HasDerivAt (fun t ↦ freeRatio (π t) (G t) (w t))
      ((∫ x, dG x - freeRatio (π a) (G a) (w a) * dw x + dKH x ∂π a) /
        (∫ x, w a x ∂π a)) a := by
  let μ := freeRatio (π a) (G a) (w a)
  let g := fun x ↦ G a x - μ * w a x
  let H := solution (κ a) g
  have hg : Measurable g := (hG a).sub ((hw a).const_mul μ)
  have bg (x) : ‖g x‖ ≤ CG a + |μ| * Cw a := by
    calc
      _ ≤ ‖G a x‖ + ‖μ * w a x‖ := norm_sub_le _ _
      _ = ‖G a x‖ + |μ| * ‖w a x‖ := by rw [norm_mul, Real.norm_eq_abs μ]
      _ ≤ _ := add_le_add (bG a x) (mul_le_mul_of_nonneg_left (bw a x) (abs_nonneg μ))
  obtain ⟨hH, ⟨B, bH⟩, _, _⟩ := of_minorization (κ a) ν ε hε positiveε m hm minor
    (π a) invariantAt hg bg (freeRatio_centered (π a) (hG a) (hw a) (bG a) (bw a) positiveAt)
  let q := fun t x ↦ (G t x - G a x) / (t-a) -
    μ * ((w t x - w a x) / (t-a)) +
      ((∫ y, H y ∂κ t x) - ∫ y, H y ∂κ a x) / (t-a)
  let d := fun x ↦ dG x - μ * dw x + dKH x
  have hq (t) : Measurable (q t) :=
    (((hG t).sub (hG a)).div_const (t-a)).sub
      ((((hw t).sub (hw a)).div_const (t-a)).const_mul μ) |>.add
        ((hH.stronglyMeasurable.integral_kernel.measurable.sub
          hH.stronglyMeasurable.integral_kernel.measurable).div_const (t-a))
  have hd : Measurable d := (hdG.sub (hdw.const_mul μ)).add hdKH
  have bd (x) : ‖d x‖ ≤ DG + |μ| * Dw + DK := by
    calc
      _ ≤ ‖dG x - μ * dw x‖ + ‖dKH x‖ := norm_add_le _ _
      _ ≤ (‖dG x‖ + ‖μ * dw x‖) + ‖dKH x‖ := add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ _ := by
        rw [norm_mul, Real.norm_eq_abs μ]
        exact add_le_add (add_le_add (bdG x)
          (mul_le_mul_of_nonneg_left (bdw x) (abs_nonneg μ))) (bdKH x)
  have hqu : TendstoUniformly q d (𝓝[≠] a) :=
    (derG.sub (Real.uniformContinuous_const_mul.comp_tendstoUniformly derw)).add derK
  have numerator := integral_tendsto_uniform π (π a) converges hq hd bd hqu
  have denominator := integral_tendsto_uniform π (π a) converges hw (hw a) (bw a)
    (uniform_continuity_of_slope bdw derw)
  have limit := numerator.div denominator (ne_of_gt positiveAt)
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply limit.congr'
  filter_upwards [invariantNear, positiveNear] with t hit hpt
  have he := freeRatio_difference (κ a) (κ t) ν ε hε positiveε m hm minor
    (π a) (π t) invariantAt hit (hG a) (hG t) (hw a) (hw t)
    (bG a) (bG t) (bw a) (bw t) positiveAt hpt
  change freeRatio (π t) (G t) (w t) - μ = _ at he
  have hnum : (∫ x, q t x ∂π t) =
      (∫ x, (G t x - G a x) - μ * (w t x - w a x) +
        ((∫ y, H y ∂κ t x) - ∫ y, H y ∂κ a x) ∂π t) / (t-a) := by
    rw [← integral_div]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    dsimp [q]
    ring
  change (∫ x, q t x ∂π t) / (∫ x, w t x ∂π t) =
    (t-a)⁻¹ • (freeRatio (π t) (G t) (w t) - μ)
  rw [he, hnum, smul_eq_mul]
  ring

end
end MindFormal.KernelPoisson
