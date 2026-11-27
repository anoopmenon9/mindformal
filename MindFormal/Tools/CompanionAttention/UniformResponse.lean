/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

/-! The one-sided uniform-preparation transfer. Two separate probability
sandwiches retain the printed error E/B, without an independence premise. -/

namespace MindFormal.CompanionAttention
noncomputable section
open Set MeasureTheory

def clip01 (x : ℝ) : ℝ := max 0 (min 1 x)

theorem clip01_lipschitz (x y : ℝ) : |clip01 x - clip01 y| ≤ |x - y| := by
  have h₁ := abs_max_sub_max_le_max (0 : ℝ) (min 1 x) 0 (min 1 y)
  have h₂ := abs_min_sub_min_le_max (1 : ℝ) x 1 y
  have h₁' : |clip01 x - clip01 y| ≤ |min 1 x - min 1 y| := by
    simpa only [clip01, sub_self, abs_zero,
      max_eq_right (abs_nonneg (min 1 x - min 1 y))] using h₁
  have h₂' : |min 1 x - min 1 y| ≤ |x - y| := by
    simpa only [sub_self, abs_zero, max_eq_right (abs_nonneg (x - y))] using h₂
  exact h₁'.trans h₂'

theorem clip01_eq {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : clip01 x = x := by
  simp only [clip01, min_eq_right hx.2, max_eq_right hx.1]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Tail characterization of the uniform distribution on [-b,b]. Both
strict and weak tails agree because this distribution has no atoms. -/
def UniformBias (Z : Ω → ℝ) (b : ℝ) : Prop :=
  ∀ r : ℝ, μ.real {ω | r < Z ω} = clip01 (1 / 2 - r / (2 * b)) ∧
    μ.real {ω | r ≤ Z ω} = clip01 (1 / 2 - r / (2 * b))

theorem uniform_response_bound {Z : Ω → ℝ} {C G : Set Ω} {b e c E ε : ℝ}
    (hb : 0 < b) (he : 0 < e) (hE : 0 ≤ E) (hZ : UniformBias (μ := μ) Z b)
    (hG : MeasurableSet G) (hprob : 1 - ε ≤ μ.real G)
    (hsign : ∀ᵐ ω ∂μ, ω ∈ G →
      (2 * E < e * Z ω + c → ω ∈ C) ∧
      (ω ∈ C → -2 * E ≤ e * Z ω + c)) :
    |μ.real C - clip01 (1 / 2 + c / (2 * b * e))| ≤ ε + E / (b * e) := by
  have hbad : μ.real Gᶜ ≤ ε := by
    rw [measureReal_compl hG, probReal_univ]
    linarith
  have hl : {ω | (2 * E - c) / e < Z ω} ≤ᵐ[μ] C ∪ Gᶜ := by
    filter_upwards [hsign] with ω hω hz
    by_cases hg : ω ∈ G
    · exact Or.inl ((hω hg).1 (by
        have hh := (div_lt_iff₀ he).mp hz
        nlinarith))
    · exact Or.inr hg
  have hu : C ≤ᵐ[μ] {ω | (-2 * E - c) / e ≤ Z ω} ∪ Gᶜ := by
    filter_upwards [hsign] with ω hω hc
    by_cases hg : ω ∈ G
    · exact Or.inl ((div_le_iff₀ he).mpr (by nlinarith [(hω hg).2 hc]))
    · exact Or.inr hg
  have hl' := (ENNReal.toReal_mono (measure_ne_top μ (C ∪ Gᶜ))
    (measure_mono_ae hl)).trans (measureReal_union_le C Gᶜ)
  have hu' := (ENNReal.toReal_mono
    (measure_ne_top μ ({ω | (-2 * E - c) / e ≤ Z ω} ∪ Gᶜ))
    (measure_mono_ae hu)).trans
      (measureReal_union_le {ω | (-2 * E - c) / e ≤ Z ω} Gᶜ)
  change μ.real {ω | (2 * E - c) / e < Z ω} ≤ μ.real C + μ.real Gᶜ at hl'
  change μ.real C ≤ μ.real {ω | (-2 * E - c) / e ≤ Z ω} + μ.real Gᶜ at hu'
  rw [(hZ _).1] at hl'
  rw [(hZ _).2] at hu'
  have hleft : 1 / 2 - ((2 * E - c) / e) / (2 * b) =
      (1 / 2 + c / (2 * b * e)) - E / (b * e) := by
    field_simp
    ring
  have hright : 1 / 2 - ((-2 * E - c) / e) / (2 * b) =
      (1 / 2 + c / (2 * b * e)) + E / (b * e) := by
    field_simp
    ring
  rw [hleft] at hl'
  rw [hright] at hu'
  have hr : 0 ≤ E / (b * e) := div_nonneg hE (mul_pos hb he).le
  have hll := clip01_lipschitz (1 / 2 + c / (2 * b * e))
    ((1 / 2 + c / (2 * b * e)) - E / (b * e))
  have hul := clip01_lipschitz ((1 / 2 + c / (2 * b * e)) + E / (b * e))
    (1 / 2 + c / (2 * b * e))
  have hlabs : |(1 / 2 + c / (2 * b * e)) -
      ((1 / 2 + c / (2 * b * e)) - E / (b * e))| = E / (b * e) := by
    rw [sub_sub_cancel, abs_of_nonneg hr]
  have huabs : |((1 / 2 + c / (2 * b * e)) + E / (b * e)) -
      (1 / 2 + c / (2 * b * e))| = E / (b * e) := by
    rw [add_sub_cancel_left, abs_of_nonneg hr]
  rw [hlabs] at hll
  rw [huabs] at hul
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hll).2],
    by linarith [(abs_le.mp hul).2]⟩

end
end MindFormal.CompanionAttention
