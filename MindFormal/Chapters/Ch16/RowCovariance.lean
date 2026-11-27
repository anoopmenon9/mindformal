import Mathlib.Probability.Moments.Covariance
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal
noncomputable section
open MeasureTheory ProbabilityTheory

/-- Covariance expansion under exactly the first and product moments used
by PM1.2. No square-integrability assumption is added. -/
theorem covariance_eq_sub_of_integrable {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (f g : X → ℝ)
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hfg : Integrable (fun x ↦ f x * g x) μ) :
    covariance f g μ = (∫ x, f x * g x ∂μ) - (∫ x, f x ∂μ) * ∫ x, g x ∂μ := by
  unfold covariance
  simp_rw [sub_mul, mul_sub]
  have ht := integral_sub (hfg.sub (hf.mul_const (∫ x, g x ∂μ)))
    ((hg.const_mul (∫ x, f x ∂μ)).sub
      (integrable_const ((∫ x, f x ∂μ) * ∫ x, g x ∂μ)))
  have h1 := integral_sub hfg (hf.mul_const (∫ x, g x ∂μ))
  have h2 := integral_sub (hg.const_mul (∫ x, f x ∂μ))
    (integrable_const ((∫ x, f x ∂μ) * ∫ x, g x ∂μ))
  simp only [Pi.sub_apply] at ht h1 h2
  rw [ht, h1, h2]
  simp only [integral_mul_const, integral_const_mul, integral_const,
    probReal_univ, one_smul]
  ring

/-- Componentwise mean/covariance form of a balanced full matrix row. -/
theorem row_mean_covariance {X K : Type*} [MeasurableSpace X] [Fintype K]
    (μ : Measure X) [IsProbabilityMeasure μ] (H w : K → X → ℝ) (d : X → ℝ)
    (hH : ∀ k, Integrable (H k) μ) (hw : ∀ k, Integrable (w k) μ)
    (hHw : ∀ k, Integrable (fun x ↦ H k x * w k x) μ)
    (balance : (∫ x, d x ∂μ) = ∑ k, ∫ x, H k x * w k x ∂μ) :
    (∑ k, (∫ x, H k x ∂μ) * ∫ x, w k x ∂μ) =
      (∫ x, d x ∂μ) - ∑ k, covariance (H k) (w k) μ := by
  simp_rw [covariance_eq_sub_of_integrable μ _ _ (hH _) (hw _) (hHw _)]
  rw [Finset.sum_sub_distrib, balance]
  ring

end
end MindFormal

