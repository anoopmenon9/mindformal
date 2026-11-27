import MindFormal.Tools.CompanionFoundations.ReadLaws
set_option linter.style.header false

namespace MindFormal.A876FoundationsRepair
noncomputable section
open MeasureTheory Set

variable {Y : Type*} [MeasurableSpace Y]

/-- Certain measurable discrimination concerns singular *record laws*,
not different input supports. -/
theorem certain_read_iff_singular (P Q : Measure Y)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    (∃ D : Set Y, MeasurableSet D ∧ Page.binaryRisk P Q D = 0) ↔ P ⟂ₘ Q := by
  constructor
  · rintro ⟨D, hD, h⟩
    have hP : P.real D = 0 := by
      have := measureReal_nonneg (μ := Q) (s := Dᶜ)
      have := measureReal_nonneg (μ := P) (s := D)
      dsimp only [Page.binaryRisk] at h
      linarith
    have hQ : Q.real Dᶜ = 0 := by
      have := measureReal_nonneg (μ := Q) (s := Dᶜ)
      have := measureReal_nonneg (μ := P) (s := D)
      dsimp only [Page.binaryRisk] at h
      linarith
    exact ⟨D, hD, (measureReal_eq_zero_iff (by finiteness)).mp hP,
      (measureReal_eq_zero_iff (by finiteness)).mp hQ⟩
  · rintro ⟨D, hD, hP, hQ⟩
    refine ⟨D, hD, ?_⟩
    simp only [Page.binaryRisk, Measure.real, hP, hQ, ENNReal.toReal_zero,
      zero_add, zero_div]

/-- On an available measurable event that is impossible under the second
source, the mixture has precisely the first source's restricted law. This
is an information statement, with no asserted native optimal decoder. -/
theorem source_only_available_event (P Q : Measure Y) {D : Set Y}
    (_hD : MeasurableSet D) (hP : P D ≠ 0) (hQ : Q D = 0) :
    (P + Q) D ≠ 0 ∧ (P + Q).restrict D = P.restrict D := by
  constructor
  · simpa only [Measure.add_apply, hQ, add_zero] using hP
  · ext S hS
    simp only [Measure.restrict_apply hS, Measure.add_apply]
    have hz : Q (S ∩ D) = 0 := measure_mono_null inter_subset_right hQ
    rw [hz, add_zero]

end
end MindFormal.A876FoundationsRepair
