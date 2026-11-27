import MindFormal.Tools.A695LearningValue.LearningKernels

set_option linter.style.header false

namespace MindFormal.A695LearningValue.LearningKernels
noncomputable section
open Set

/-- Uniform cubic errors preserve both endpoint-to-peak coefficient gaps
for sufficiently short positive pairings on the full allowed gap interval. -/
theorem short_spacing_endpoints : ∃ δ : ℝ, 0 < δ ∧ ∀ p : ℝ, 0 < p → p < δ →
    twoCoefficient (1/2) p 0 < twoCoefficient (1/2) p (6/7) ∧
    twoCoefficient (1/2) p 3 < twoCoefficient (1/2) p (6/7) := by
  have hβ : (1/2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have h0 : kernel (1/2) 0 < kernel (1/2) (6/7) := by
    simpa only [half_peak] using kernel_unique_peak hβ
      (by rw [half_peak]; norm_num : (0 : ℝ) ≠ peak (1/2))
  have h3 : kernel (1/2) 3 < kernel (1/2) (6/7) := by
    simpa only [half_peak] using kernel_unique_peak hβ
      (by rw [half_peak]; norm_num : (3 : ℝ) ≠ peak (1/2))
  let δ := min (kernel (1/2) (6/7)-kernel (1/2) 0)
    (kernel (1/2) (6/7)-kernel (1/2) 3)/24
  have hδ : 0 < δ := div_pos (lt_min (sub_pos.mpr h0) (sub_pos.mpr h3)) (by norm_num)
  refine ⟨δ,hδ,fun p hp hpd ↦ ?_⟩
  have hv := twoCoefficient_error (β := (1/2 : ℝ)) (by norm_num) (by norm_num) hp.le
    (by norm_num : (6/7 : ℝ) ∈ Icc (0 : ℝ) 3)
  have hn (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 3)
      (hg : 12*p < kernel (1/2) (6/7)-kernel (1/2) z) :
      twoCoefficient (1/2) p z < twoCoefficient (1/2) p (6/7) := by
    have hzerr := twoCoefficient_error (β := (1/2 : ℝ))
      (by norm_num) (by norm_num) hp.le hz
    have hpos := mul_pos (sq_pos_of_pos hp) (sub_pos.mpr hg)
    have hleft := (abs_le.mp hzerr).2
    have hright := (abs_le.mp hv).1
    norm_num only [show (3 : ℝ)+3=6 by norm_num] at hleft hright
    nlinarith
  have hp24 : 24*p < min (kernel (1/2) (6/7)-kernel (1/2) 0)
      (kernel (1/2) (6/7)-kernel (1/2) 3) := by
    simpa only [mul_comm] using (lt_div_iff₀ (by norm_num : (0 : ℝ) < 24)).mp hpd
  constructor
  · apply hn 0 (by norm_num)
    linarith [min_le_left (kernel (1/2) (6/7)-kernel (1/2) 0)
      (kernel (1/2) (6/7)-kernel (1/2) 3)]
  · apply hn 3 (by norm_num)
    linarith [min_le_right (kernel (1/2) (6/7)-kernel (1/2) 0)
      (kernel (1/2) (6/7)-kernel (1/2) 3)]

end
end MindFormal.A695LearningValue.LearningKernels
