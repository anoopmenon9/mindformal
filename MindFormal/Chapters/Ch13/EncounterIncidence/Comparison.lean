import MindFormal.Chapters.Ch13.EncounterIncidence.Statistics
set_option linter.style.header false

namespace MindFormal.EncounterIncidence
noncomputable section
open Set MeasureTheory Prospect DescriptionWeights DescriptionWeightsAlgebra

variable {C : Type*} [Fintype C] {σ χ g P K d : ℝ} {S : Set ℝ} {i : C}

/-- The full conditional comparison at one interior p. The active crossing
case is conditional on DW2.5's actual intercept bounds; the initial identity
retains clipping and both one-sided zero-presence cases. -/
structure ComparisonLaw (F : AffineFamily (σ := σ) χ g P K d S i)
    (p C₁ C₀ : ℝ) : Prop where
  rectified : (F.field p).weight χ g i - exposureWeight p C₁ C₀ =
    max (intercept χ g P K d + slope P K * p) 0 -
      p * C₁ / (p * C₁ + (1 - p) * C₀)
  active : 0 ≤ intercept χ g P K d + slope P K * p →
    (F.field p).weight χ g i - exposureWeight p C₁ C₀ =
      intercept χ g P K d + slope P K * p - p * C₁ / (p * C₁ + (1 - p) * C₀)
  clipped : intercept χ g P K d + slope P K * p ≤ 0 →
    (F.field p).weight χ g i = 0 ∧
      (F.field p).weight χ g i - exposureWeight p C₁ C₀ = -exposureWeight p C₁ C₀
  rescaled : C₀ ≠ 0 → exposureWeight p C₁ C₀ = exposureWeight p (C₁ / C₀) 1
  matched_general : C₁ = C₀ → 0 < C₀ →
    (F.field p).weight χ g i - exposureWeight p C₁ C₀ =
      max (intercept χ g P K d + slope P K * p) 0 - p
  opposite_if_interior : 0 < (F.field p).weight χ g i → (F.field p).weight χ g i < 1 →
    ∃ rLow rHigh : ℝ, 0 < rLow ∧ rLow < rHigh ∧
      0 < p * rLow + (1 - p) * 1 ∧ 0 < p * rHigh + (1 - p) * 1 ∧
      0 < (F.field p).weight χ g i - exposureWeight p rLow 1 ∧
      (F.field p).weight χ g i - exposureWeight p rHigh 1 < 0
  calibrated_interior :
    0 < K → 0 < intercept χ g P K d → intercept χ g P K d < 1 - slope P K →
    0 < crossing χ g K d ∧ crossing χ g K d < 1 ∧
    0 < (F.field p).weight χ g i ∧ (F.field p).weight χ g i < 1 ∧
    (C₁ = C₀ → 0 < C₀ →
      (F.field p).weight χ g i - exposureWeight p C₁ C₀ =
        (1 - slope P K) * (crossing χ g K d - p) ∧
      ((F.field p).weight χ g i = exposureWeight p C₁ C₀ ↔ p = crossing χ g K d) ∧
      (exposureWeight p C₁ C₀ < (F.field p).weight χ g i ↔ p < crossing χ g K d) ∧
      ((F.field p).weight χ g i < exposureWeight p C₁ C₀ ↔ crossing χ g K d < p)) ∧
    (∃ rLow rHigh : ℝ, 0 < rLow ∧ rLow < rHigh ∧
      0 < p * rLow + (1 - p) * 1 ∧ 0 < p * rHigh + (1 - p) * 1 ∧
      0 < (F.field p).weight χ g i - exposureWeight p rLow 1 ∧
      (F.field p).weight χ g i - exposureWeight p rHigh 1 < 0) ∧
    (∀ r : ℝ, 0 < r →
      (exposureWeight p r 1 < (F.field p).weight χ g i ↔
        r < (F.field p).weight χ g i * (1 - p) /
          (p * (1 - (F.field p).weight χ g i))) ∧
      ((F.field p).weight χ g i < exposureWeight p r 1 ↔
        (F.field p).weight χ g i * (1 - p) /
          (p * (1 - (F.field p).weight χ g i)) < r))

theorem affine_comparison (F : AffineFamily (σ := σ) χ g P K d S i)
    (hχ : 0 < χ) (hP : 0 < P) (hPK : 0 < P + K)
    {p C₁ C₀ : ℝ} (hpS : p ∈ S) (hp : 0 < p) (hp1 : p < 1) :
    ComparisonLaw F p C₁ C₀ := by
  have hf := family_read F hχ hPK.ne' p hpS
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hf]
    rfl
  · intro ha
    rw [hf, max_eq_left ha]
    rfl
  · intro ha
    rw [hf, max_eq_right ha]
    simp
  · exact ratio_scale
  · intro hmatch hpos
    rw [hf, hmatch, matched_ratio hp hp1 hpos]
  · exact opposite_gaps hp hp1
  · intro hK hA hA1
    have hb := slope_bounds hP hK
    have hc := crossing_formula (g := g) (d := d) hχ.ne' hK.ne' hPK.ne'
    obtain ⟨hc0, hc1, hi, _⟩ := affine_crossing hb.1 hb.2 hA hA1
    obtain ⟨_, hw0, hw1, he, heq, hlo, hhi⟩ := hi p hp hp1
    rw [hc] at hc0 hc1 he heq hlo hhi
    have hw0' : 0 < (F.field p).weight χ g i := by
      rw [hf, max_eq_left hw0.le]
      exact hw0
    have hw1' : (F.field p).weight χ g i < 1 := by
      rw [hf, max_eq_left hw0.le]
      exact hw1
    refine ⟨hc0, hc1, hw0', hw1', ?_, opposite_gaps hp hp1 hw0' hw1', ?_⟩
    · intro hmatch hpos
      rw [hmatch, matched_ratio hp hp1 hpos, hf]
      exact ⟨he, heq, hlo, hhi⟩
    · intro r hr
      exact ratio_threshold hp hp1 hw1' hr

end
end MindFormal.EncounterIncidence
