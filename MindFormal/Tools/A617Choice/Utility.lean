import Mathlib

set_option linter.style.header false

namespace MindFormal.A617Choice
noncomputable section

/-- RT1.16: two finite-dose factors are calibrated separately. Testing
all contrasts is equivalent to equality of both coefficients; a restricted
delivery span only needs the equality on that span. -/
theorem finite_dose_calibration (γp γm dp dm χ wp wm : ℝ) :
    (∀ x y : ℝ, γp * dp * x - γm * dm * y = χ * (wp * x - wm * y)) ↔
      γp * dp = χ * wp ∧ γm * dm = χ * wm := by
  constructor
  · intro h
    have hp := h 1 0
    have hm := h 0 1
    constructor <;> linarith
  · rintro ⟨hp, hm⟩ x y
    rw [hp, hm]
    ring

theorem unequal_dose_contrast (dp dm : ℝ) :
    (2 : ℝ) - 1 = 1 - 0 ∧
    (dp * 2 - dm * 1) - (dp * 1 - dm * 0) = dp - dm := by constructor <;> ring

end
end MindFormal.A617Choice
