import MindFormal.Tools.ConditionalMomentClosure

set_option linter.style.header false

namespace MindFormal.A695LearningValue
noncomputable section
open MeasureTheory

/-- The covariance correction needs integrable factors and product, not
independence or separate second moments. -/
theorem integral_mul_centered {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (f g : Ω → ℝ)
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hfg : Integrable (fun ω ↦ f ω * g ω) μ) :
    (∫ ω, f ω * g ω ∂μ) = (∫ ω, f ω ∂μ) * (∫ ω, g ω ∂μ) +
      ∫ ω, (f ω - ∫ z, f z ∂μ) * (g ω - ∫ z, g z ∂μ) ∂μ := by
  let F := ∫ ω, f ω ∂μ
  let G := ∫ ω, g ω ∂μ
  have he (ω : Ω) : (f ω - F) * (g ω - G) =
      (f ω * g ω - G * f ω) - F * g ω + F * G := by ring
  have hi : Integrable (fun ω ↦ f ω * g ω - G * f ω - F * g ω) μ :=
    (hfg.sub (hf.const_mul G)).sub (hg.const_mul F)
  have hfgG : Integrable (fun ω ↦ f ω * g ω - G * f ω) μ :=
    hfg.sub (hf.const_mul G)
  have hs : (∫ ω, (f ω - F) * (g ω - G) ∂μ) =
      (∫ ω, f ω * g ω ∂μ) - F * G := by
    simp_rw [he]
    rw [integral_add hi (integrable_const (F * G)),
      integral_sub hfgG (hg.const_mul F),
      integral_sub hfg (hf.const_mul G), integral_const_mul, integral_const_mul]
    simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
    dsimp only [F, G]
    ring
  change _ = F * G + ∫ ω, (f ω - F) * (g ω - G) ∂μ
  rw [hs]
  ring

end
end MindFormal.A695LearningValue
