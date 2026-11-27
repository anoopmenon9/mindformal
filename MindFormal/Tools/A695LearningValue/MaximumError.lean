import MindFormal.Tools.A695LearningValue.OUScale

set_option linter.style.header false

namespace MindFormal.A695LearningValue
noncomputable section
open Set

/-- A uniform error on the complete compact paths bounds their maxima,
including both endpoints. -/
theorem pathMaximum_error {H δ : ℝ} (hH : 0 ≤ H)
    (f g : C(HorizonTime H, ℝ)) (he : ∀ t, |f t - g t| ≤ δ) :
    |pathMaximum f-pathMaximum g| ≤ δ := by
  obtain ⟨s,hs⟩ := pathMaximum_attained hH f
  obtain ⟨t,ht⟩ := pathMaximum_attained hH g
  apply abs_le.mpr
  constructor
  · have hh := (abs_le.mp (he t)).1
    have hf := le_pathMaximum f t
    rw [ht] at hh
    linarith
  · have hh := (abs_le.mp (he s)).2
    have hg := le_pathMaximum g s
    rw [hs] at hh
    linarith

theorem pathMaximum_scaled_error {H δ m : ℝ} (hH : 0 ≤ H) (hm : 0 < m)
    (f g : C(HorizonTime H, ℝ)) (he : ∀ t, |f t - m * g t| ≤ δ) :
    |pathMaximum (m⁻¹ • f)-pathMaximum g| ≤ δ/m := by
  apply pathMaximum_error hH
  intro t
  have hid : m⁻¹*f t-g t=(f t-m*g t)/m := by field_simp
  change |m⁻¹*f t-g t| ≤ _
  rw [hid,abs_div,abs_of_pos hm]
  exact div_le_div_of_nonneg_right (he t) hm.le

end
end MindFormal.A695LearningValue
