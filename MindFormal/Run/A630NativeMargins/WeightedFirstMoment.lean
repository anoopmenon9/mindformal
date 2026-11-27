import MindFormal.Run.A630NativeMargins.WeightedMaximal
import MindFormal.Tools.ReflectedOU.Exponential
import Mathlib.Probability.Moments.Variance

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630NativeMargins
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld ItoFiltration
open CountableScopeRepair OriginalWindows
open scoped NNReal ENNReal BigOperators Topology

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {H : ℝ≥0} {X : ℝ≥0 → Ω → ℝ} {loading : ℝ≥0 × Ω → J → ℝ}

/-- Doob's square estimate gives the factor two in RP4 without an
assumed moment or an assumed mean of the original innovation. -/
theorem discounted_excursion_mean (w : ℕ → Window hB H X loading)
    (cover : ∀ᵐ ω ∂μ, ∃ k, (w k).time ω = H) {G ν : ℝ} (hν : 0 < ν) (hG : 0 ≤ G)
    (bound : ∀ ω, ∀ t ∈ Ioc 0 H, ∑ j, loading (t, ω) j ^ 2 ≤ G ^ 2) :
    (∫ ω, innovationSup H (discountedPrimitive ν H X) ω ∂μ) ≤
      2 * ReflectedOU.chi ν G H := by
  obtain ⟨hm,_,h2⟩ := discounted_excursion_memLp w cover hν bound
  have hv := variance_nonneg (innovationSup H (discountedPrimitive ν H X)) μ
  rw [variance_eq_sub hm] at hv
  have hc := ReflectedOU.chi_sq (G := G) hν H.coe_nonneg
  rw [← mul_div_assoc, ← hc] at h2
  have hc0 : 0 ≤ ReflectedOU.chi ν G H := mul_nonneg hG (Real.sqrt_nonneg _)
  simp only [Pi.pow_apply] at hv
  have hm0 : 0 ≤ ∫ ω, innovationSup H (discountedPrimitive ν H X) ω ∂μ :=
    integral_nonneg fun _ ↦ ENNReal.toReal_nonneg
  nlinarith

end
end MindFormal.A630NativeMargins
