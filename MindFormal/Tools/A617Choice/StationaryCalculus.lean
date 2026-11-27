import Mathlib

set_option linter.style.header false

namespace MindFormal.A617Choice
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The extra printed stationary differentiation/integrability hold,
expressed by path derivatives and a common integrable local Lipschitz bound.
It contains no expectation derivative or desired zero expectation. -/
structure SquareDifferentiation (C dotC : Ω → ℝ) where
  curve : ℝ → Ω → ℝ
  anchor : ∀ ω, curve 0 ω = C ω
  law : ∀ t, IdentDistrib (fun ω ↦ (curve t ω) ^ 2) (fun ω ↦ (C ω) ^ 2) μ μ
  initial : Integrable (fun ω ↦ (C ω) ^ 2) μ
  product : Integrable (fun ω ↦ C ω * dotC ω) μ
  derivative : ∀ᵐ ω ∂μ, HasDerivAt (fun t ↦ curve t ω) (dotC ω) 0
  neighborhood : Set ℝ
  near : neighborhood ∈ 𝓝 (0 : ℝ)
  bound : Ω → ℝ
  bound_integrable : Integrable bound μ
  lipschitz : ∀ᵐ ω ∂μ, LipschitzOnWith (Real.nnabs (bound ω))
    (fun t ↦ (curve t ω) ^ 2) neighborhood

theorem stationary_presence_product {C dotC : Ω → ℝ}
    (S : SquareDifferentiation (μ := μ) C dotC) :
    (∫ ω, C ω * dotC ω ∂μ) = 0 := by
  have h0 : Integrable (fun ω ↦ (S.curve 0 ω) ^ 2) μ := by
    simpa only [S.anchor] using S.initial
  have hd : ∀ᵐ ω ∂μ, HasDerivAt (fun t ↦ (S.curve t ω) ^ 2)
      (2 * (C ω * dotC ω)) 0 := by
    filter_upwards [S.derivative] with ω hω
    convert hω.pow 2 using 1
    simp [S.anchor]
    ring
  have hh := (hasDerivAt_integral_of_dominated_loc_of_lip S.near
    (Filter.Eventually.of_forall fun t ↦ (S.law t).aemeasurable_fst.aestronglyMeasurable)
    h0 ((S.product.const_mul 2).aestronglyMeasurable) S.lipschitz S.bound_integrable hd).2
  have he : (fun t ↦ ∫ ω, (S.curve t ω) ^ 2 ∂μ) =
      fun _t ↦ ∫ ω, (C ω) ^ 2 ∂μ := funext fun t ↦ (S.law t).integral_eq
  rw [he, integral_const_mul] at hh
  have hz := hh.unique (hasDerivAt_const (0 : ℝ) (∫ ω, (C ω) ^ 2 ∂μ))
  linarith

theorem stationary_retention {C dotC : Ω → ℝ} (τ : ℝ)
    (S : SquareDifferentiation (μ := μ) C dotC) :
    (∫ ω, C ω * (C ω / τ - dotC ω) ∂μ) = (∫ ω, (C ω) ^ 2 ∂μ) / τ := by
  have he (ω : Ω) : C ω * (C ω / τ - dotC ω) = (C ω) ^ 2 / τ - C ω * dotC ω := by ring
  simp_rw [he]
  rw [integral_sub (S.initial.div_const τ) S.product, integral_div,
    stationary_presence_product S, sub_zero]

end
end MindFormal.A617Choice
