import MindFormal.Tools.BrownianMaximal
set_option linter.style.header false

namespace MindFormal.CompanionNoisePilot
noncomputable section
open Set MeasureTheory

/-- A measurable success event inside an arbitrary raw tube and a common
full-measure construction event. Its probability uses the raw outer
failure measure; no uncountable-supremum measurability is assumed. -/
theorem measurable_success_core {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (T A : Set Ω)
    (hA : MeasurableSet A) (ha : ∀ᵐ ω ∂μ, ω ∈ A)
    (b : ℝ) (hb : μ.real Tᶜ ≤ b) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - b ≤ μ.real E ∧ E ⊆ T ∩ A := by
  let C := toMeasurable μ Tᶜ
  have hc : MeasurableSet C := measurableSet_toMeasurable μ Tᶜ
  have hm : μ.real C = μ.real Tᶜ := congrArg ENNReal.toReal (measure_toMeasurable Tᶜ)
  have he : μ.real (Cᶜ ∩ A) = μ.real Cᶜ := by
    apply congrArg ENNReal.toReal
    apply measure_congr
    filter_upwards [ha] with ω hω
    simp only [mem_inter_iff, hω, and_true]
  refine ⟨Cᶜ ∩ A, hc.compl.inter hA, ?_, ?_⟩
  · rw [he]
    have hh := probReal_add_probReal_compl (μ := μ) hc
    linarith
  · intro ω hω
    refine ⟨?_, hω.2⟩
    by_contra h
    exact hω.1 (subset_toMeasurable μ Tᶜ h)

end
end MindFormal.CompanionNoisePilot
