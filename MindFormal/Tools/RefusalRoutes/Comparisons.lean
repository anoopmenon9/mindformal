import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic
set_option linter.style.header false

/-! Fixed represented comparisons and the normalization cost of conditioning.
These are algebraic tools; the native applications retain their actual records. -/

namespace MindFormal.RefusalRoutes
noncomputable section
open MeasureTheory Set

theorem quasilinear_trade (seller buyer slopeS slopeB cashS cashB price : ℝ)
    (hs : 0 < slopeS) (hb : 0 < slopeB) :
    (slopeS * (cashS + price) - (seller + slopeS * cashS) =
      slopeS * (price - seller / slopeS)) ∧
    (buyer + slopeB * (cashB - price) - slopeB * cashB =
      slopeB * (buyer / slopeB - price)) ∧
    ((0 < slopeS * (cashS + price) - (seller + slopeS * cashS) ∧
      0 < buyer + slopeB * (cashB - price) - slopeB * cashB) ↔
      seller / slopeS < price ∧ price < buyer / slopeB) := by
  have h1 : slopeS * (cashS + price) - (seller + slopeS * cashS) =
      slopeS * (price - seller / slopeS) := by field_simp; ring
  have h2 : buyer + slopeB * (cashB - price) - slopeB * cashB =
      slopeB * (buyer / slopeB - price) := by field_simp; ring
  exact ⟨h1, h2, by rw [h1, h2]; simp only [mul_pos_iff_of_pos_left hs,
    mul_pos_iff_of_pos_left hb, sub_pos]⟩

theorem affordable_midpoint (s b funds : ℝ) (h : s < b)
    (hzero : 0 ≤ (s + b) / 2) (hfund : (s + b) / 2 ≤ funds) :
    ∃ price, 0 ≤ price ∧ price ≤ funds ∧ s < price ∧ price < b :=
  ⟨(s + b) / 2, hzero, hfund, by linarith, by linarith⟩

theorem interval_nonempty (s b : ℝ) : (∃ p, s < p ∧ p < b) ↔ s < b := by
  constructor
  · rintro ⟨p, hp, hp'⟩; exact hp.trans hp'
  · intro h; exact ⟨(s + b) / 2, by linarith, by linarith⟩

theorem ownership_gap (p₁ p₂ d₁ d₂ : ℝ)
    (h12 : p₁ < p₂) (hgap : p₂ < p₁ + d₁) (hother : p₁ < p₂ + d₂) :
    (¬ ∃ p, p₁ + d₁ < p ∧ p < p₂) ∧
    (¬ ∃ p, p₂ + d₂ < p ∧ p < p₁) ∧ p₁ < p₂ := by
  exact ⟨fun ⟨p, hp, hp'⟩ ↦ (not_lt_of_ge hgap.le) (hp.trans hp'),
    fun ⟨p, hp, hp'⟩ ↦ (not_lt_of_ge hother.le) (hp.trans hp'), h12⟩

theorem conditional_ratio {a b c d epsilon : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 ≤ c) (hcd : c ≤ d)
    (he : 0 ≤ epsilon) (hed : epsilon < d)
    (hac : |a - c| ≤ epsilon) (hbd : |b - d| ≤ epsilon) :
    |a / b - c / d| ≤ min 1 (2 * epsilon / (d - epsilon)) := by
  have hd : 0 < d := he.trans_lt hed
  have hb : 0 < b := by have h := (abs_le.mp hbd).1; linarith
  have hdb : d - epsilon ≤ b := by have h := (abs_le.mp hbd).1; linarith
  have hcb : 0 ≤ c / d := div_nonneg hc hd.le
  have hcb1 : c / d ≤ 1 := (div_le_one hd).mpr hcd
  apply le_min
  · exact abs_le.mpr ⟨by linarith [div_nonneg ha hb.le, (div_le_one hb).mpr hab],
      by linarith [div_nonneg ha hb.le, (div_le_one hb).mpr hab]⟩
  · calc
      |a / b - c / d| = |(a - c) / b + (c / d) * ((d - b) / b)| := by
        congr 1; field_simp; ring
      _ ≤ |(a - c) / b| + |(c / d) * ((d - b) / b)| := abs_add_le _ _
      _ ≤ epsilon / b + epsilon / b := by
        rw [abs_div, abs_of_pos hb, abs_mul, abs_of_nonneg hcb, abs_div, abs_of_pos hb]
        apply add_le_add (div_le_div_of_nonneg_right hac hb.le)
        exact (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (by simpa only [abs_sub_comm] using hbd) hb.le) hcb).trans
          (mul_le_of_le_one_left (div_nonneg he hb.le) hcb1)
      _ = 2 * epsilon / b := by ring
      _ ≤ 2 * epsilon / (d - epsilon) :=
        div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hed) hdb

variable {Ω Z : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem coupled_event_error (actual reference : Ω → Z) (S : Set Z) {epsilon : ℝ}
    (hm : μ.real {ω | actual ω ≠ reference ω} ≤ epsilon) :
    |μ.real (actual ⁻¹' S) - μ.real (reference ⁻¹' S)| ≤ epsilon := by
  have cover (f g : Ω → Z) : f ⁻¹' S ⊆ (g ⁻¹' S) ∪ {ω | f ω ≠ g ω} := by
    intro ω hω
    change f ω ∈ S at hω
    by_cases he : f ω = g ω
    · exact Or.inl (show g ω ∈ S from he ▸ hω)
    · exact Or.inr he
  have h1 := (measureReal_mono (μ := μ) (cover actual reference)).trans (measureReal_union_le _ _)
  have h2 := (measureReal_mono (μ := μ) (cover reference actual)).trans (measureReal_union_le _ _)
  have heq : {ω | reference ω ≠ actual ω} = {ω | actual ω ≠ reference ω} := by
    ext ω; exact ne_comm
  rw [heq] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end
end MindFormal.RefusalRoutes
