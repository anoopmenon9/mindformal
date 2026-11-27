import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory
attribute [local instance] Classical.propDecidable

/-- Averaging the pointwise probe comparison over a fixed admitted
threshold distribution retains its actual CDF, including every atom and
the two clipped endpoints. No independence from a future success is used. -/
theorem threshold_average (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (p : ℝ → ℝ) (hp : Integrable p ρ) {m δ ε : ℝ}
    (h01 : ∀ θ, 0 ≤ p θ ∧ p θ ≤ 1)
    (hl : ∀ θ, (if θ ≤ m - δ then (1 : ℝ) else 0) - ε ≤ p θ)
    (hu : ∀ θ, p θ ≤ (if θ ≤ m + δ then (1 : ℝ) else 0) + ε) :
    max 0 (ρ.real (Iic (m - δ)) - ε) ≤ (∫ θ, p θ ∂ρ) ∧
      (∫ θ, p θ ∂ρ) ≤ min 1 (ρ.real (Iic (m + δ)) + ε) := by
  have hind (c : ℝ) : Integrable (fun θ : ℝ ↦ if θ ≤ c then (1 : ℝ) else 0) ρ := by
    exact (integrable_const 1).indicator measurableSet_Iic
  have he (c : ℝ) : (∫ θ : ℝ, (if θ ≤ c then (1 : ℝ) else 0) ∂ρ) = ρ.real (Iic c) := by
    change (∫ θ : ℝ, (Iic c).indicator (fun _ ↦ (1 : ℝ)) θ ∂ρ) = _
    rw [integral_indicator_const _ measurableSet_Iic]
    simp
  have hlo := integral_mono_ae ((hind _).sub (integrable_const ε)) hp (.of_forall hl)
  have hup := integral_mono_ae hp ((hind _).add (integrable_const ε)) (.of_forall hu)
  simp only [Pi.sub_apply, Pi.add_apply] at hlo hup
  rw [integral_sub (hind _) (integrable_const ε), he] at hlo
  rw [integral_add (hind _) (integrable_const ε), he] at hup
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hlo hup
  refine ⟨max_le (integral_nonneg fun θ ↦ (h01 θ).1) hlo, le_min ?_ hup⟩
  have hh := integral_mono_ae hp (integrable_const (1 : ℝ)) (.of_forall fun θ ↦ (h01 θ).2)
  simpa using hh

end
end MindFormal.A695LearningValue
