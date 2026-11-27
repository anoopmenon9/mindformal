import MindFormal.Chapters.Ch13.ProspectExposure
import MindFormal.Tools.DescriptionWeightsAlgebra.Affine
set_option linter.style.header false

namespace MindFormal.EncounterIncidence
noncomputable section
open Prospect DescriptionWeightsAlgebra

theorem ratio_bounds {p C₁ C₀ : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hC₁ : 0 ≤ C₁) (hC₀ : 0 ≤ C₀) (hd : 0 < p * C₁ + (1 - p) * C₀) :
    0 ≤ exposureWeight p C₁ C₀ ∧ exposureWeight p C₁ C₀ ≤ 1 ∧
    (exposureWeight p C₁ C₀ = 0 ↔ C₁ = 0) ∧
    (exposureWeight p C₁ C₀ = 1 ↔ C₀ = 0) := by
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  refine ⟨div_nonneg (mul_nonneg hp.le hC₁) hd.le, ?_, ?_, ?_⟩
  · exact (div_le_one hd).mpr (by nlinarith [mul_nonneg hq.le hC₀])
  · simp [exposureWeight, div_eq_zero_iff, hd.ne', hp.ne']
  · rw [exposureWeight, div_eq_one_iff_eq hd.ne']
    constructor
    · intro h
      have : (1 - p) * C₀ = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hq.ne'
    · intro h
      simp [h]

theorem ratio_positive {p C₁ C₀ : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hC₁ : 0 < C₁) (hC₀ : 0 < C₀) :
    0 < p * C₁ + (1 - p) * C₀ ∧
    0 < exposureWeight p C₁ C₀ ∧ exposureWeight p C₁ C₀ < 1 := by
  have hd : 0 < p * C₁ + (1 - p) * C₀ := by positivity
  exact ⟨hd, div_pos (mul_pos hp hC₁) hd,
    (div_lt_one hd).mpr (by nlinarith [mul_pos (sub_pos.mpr hp1) hC₀])⟩

theorem ratio_scale {p C₁ C₀ : ℝ} (hC₀ : C₀ ≠ 0) :
    exposureWeight p C₁ C₀ = exposureWeight p (C₁ / C₀) 1 := by
  unfold exposureWeight
  field_simp

theorem matched_ratio {p C : ℝ} (hp : 0 < p) (hp1 : p < 1) (hC : 0 < C) :
    exposureWeight p C C = p :=
  (exposure_tests hp hp1 (by nlinarith : 0 < p * C + (1 - p) * C)).2.2.mpr rfl

/-- Every comparison here uses the same fixed p and weight w. Varying r
varies conditional presence, not a fitted response or description parameter. -/
theorem ratio_threshold {p w r : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hw1 : w < 1) (hr : 0 < r) :
    (exposureWeight p r 1 < w ↔ r < w * (1 - p) / (p * (1 - w))) ∧
    (w < exposureWeight p r 1 ↔ w * (1 - p) / (p * (1 - w)) < r) := by
  have hd : 0 < p * r + (1 - p) * 1 := by positivity
  have ht : 0 < p * (1 - w) := mul_pos hp (sub_pos.mpr hw1)
  unfold exposureWeight
  constructor
  · rw [div_lt_iff₀ hd, lt_div_iff₀ ht]
    constructor <;> intro h <;> nlinarith
  · rw [lt_div_iff₀ hd, div_lt_iff₀ ht]
    constructor <;> intro h <;> nlinarith

theorem opposite_gaps {p w : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hw : 0 < w) (hw1 : w < 1) :
    ∃ rLow rHigh : ℝ, 0 < rLow ∧ rLow < rHigh ∧
      0 < p * rLow + (1 - p) * 1 ∧ 0 < p * rHigh + (1 - p) * 1 ∧
      0 < w - exposureWeight p rLow 1 ∧ w - exposureWeight p rHigh 1 < 0 := by
  let threshold := w * (1 - p) / (p * (1 - w))
  have ht : 0 < threshold := by dsimp [threshold]; positivity
  have hl : 0 < threshold / 2 := by positivity
  have hh : 0 < 2 * threshold := by positivity
  refine ⟨threshold / 2, 2 * threshold, hl, by linarith, by positivity,
    by positivity, ?_, ?_⟩
  · apply sub_pos.mpr
    apply (ratio_threshold hp hp1 hw1 hl).1.mpr
    change _ < threshold
    linarith
  · apply sub_neg.mpr
    apply (ratio_threshold hp hp1 hw1 hh).2.mpr
    change threshold < _
    linarith

theorem complement_ratio {p C₁ C₀ : ℝ} (hd : 0 < p * C₁ + (1 - p) * C₀) :
    0 < (1 - p) * C₀ + (1 - (1 - p)) * C₁ ∧
    exposureWeight (1 - p) C₀ C₁ = 1 - exposureWeight p C₁ C₀ ∧
    exposureWeight p C₁ C₀ + exposureWeight (1 - p) C₀ C₁ = 1 ∧
    ¬(exposureWeight p C₁ C₀ < p ∧ exposureWeight (1 - p) C₀ C₁ < 1 - p) := by
  have he : (1 - p) * C₀ + (1 - (1 - p)) * C₁ = p * C₁ + (1 - p) * C₀ := by ring
  have hc : exposureWeight (1 - p) C₀ C₁ = 1 - exposureWeight p C₁ C₀ := by
    unfold exposureWeight
    rw [he]
    field_simp
    ring
  exact ⟨by rwa [he], hc, by linarith, by intro h; linarith [h.1, h.2]⟩

end
end MindFormal.EncounterIncidence
