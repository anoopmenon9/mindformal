import MindFormal.Tools.A699Shared.PastConfidence
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory
variable {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem conditionalProbability_compl (m : MeasurableSpace Ω) (hm : m ≤ m₀)
    {B : Set Ω} (hB : MeasurableSet[m₀] B) :
    conditionalProbability μ m Bᶜ =ᵐ[μ] fun ω ↦ 1-conditionalProbability μ m B ω := by
  have he : Bᶜ.indicator (fun _ ↦ (1 : ℝ)) =
      (fun _ ↦ (1 : ℝ))-B.indicator (fun _ ↦ (1 : ℝ)) := by
    funext ω
    by_cases hω : ω ∈ B <;> simp [hω]
  unfold conditionalProbability
  rw [he]
  filter_upwards [condExp_sub (integrable_const (μ := μ) (1 : ℝ))
    ((integrable_const (μ := μ) (1 : ℝ)).indicator hB) m] with ω hω
  simpa only [condExp_const hm,Pi.sub_apply] using hω

end
end MindFormal.A699Shared
