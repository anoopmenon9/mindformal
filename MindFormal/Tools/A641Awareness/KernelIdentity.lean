import Mathlib

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A641Awareness
noncomputable section
open MeasureTheory Set

/-- All bounded measurable scores determine the entire declared record
distribution. Indicator scores supply necessity, with no continuity or
finite-record restriction. -/
theorem record_eq_iff_bounded_scores {R : Type*} [MeasurableSpace R]
    (μ ν : Measure R) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    μ=ν ↔ ∀ f : R → ℝ,Measurable f → (∃ C,∀ r,|f r| ≤ C) →
      (∫ r,f r ∂μ)=(∫ r,f r ∂ν) := by
  constructor
  · intro h f _ _
    rw [h]
  · intro h
    apply Measure.ext
    intro s hs
    have he := h (s.indicator (fun _ ↦ (1:ℝ))) (measurable_const.indicator hs)
      ⟨1,fun r ↦ by by_cases hr : r ∈ s <;> simp [hr]⟩
    simp only [integral_indicator_const (1:ℝ) hs,smul_eq_mul,mul_one] at he
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ s) (measure_ne_top ν s)).mp he

end
end MindFormal.A641Awareness
