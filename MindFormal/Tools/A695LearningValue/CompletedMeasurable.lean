import Mathlib.MeasureTheory.Measure.Filter

set_option linter.style.header false

namespace MindFormal.A695LearningValue
open Set MeasureTheory

/-- A completion hypothesis transfers measurability to an almost surely
equal version even when the smaller sigma algebra is not the ambient one. -/
theorem measurable_of_null_complete {Ω S : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace S] (μ : Measure Ω) (m : MeasurableSpace Ω)
    (hnull : ∀ A : Set Ω, μ A=0 → MeasurableSet[m] A)
    {X Y : Ω → S} (hY : Measurable[m] Y) (he : X =ᵐ[μ] Y) :
    Measurable[m] X := by
  let D := {ω | X ω ≠ Y ω}
  have hD : μ D=0 := by
    change (∀ᵐ ω ∂μ,X ω=Y ω) at he
    exact ae_iff.mp he
  intro A hA
  have hXA : μ (X ⁻¹' A ∩ D)=0 := measure_mono_null inter_subset_right hD
  have hs : X ⁻¹' A=(Y ⁻¹' A \ D) ∪ (X ⁻¹' A ∩ D) := by
    ext ω
    by_cases h : X ω=Y ω <;> simp [D,h]
  rw [hs]
  exact ((hY hA).diff (hnull D hD)).union (hnull _ hXA)

end MindFormal.A695LearningValue
