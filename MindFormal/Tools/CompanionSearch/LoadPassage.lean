/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Tools.CompanionSearch.PassageMean
import MindFormal.Tools.A699Shared.HeldStrict

/-! Full fixed-support waiting prices and crossing laws, with the clipping plateau. -/
namespace MindFormal.CompanionSearch
noncomputable section
open Set MeasureTheory ProbabilityTheory A699Shared
open scoped NNReal ENNReal

def loadTarget (z P g D : ℝ) : ℝ := max (z / (P + D) - g) 0

theorem load_target_order {z P g D₁ D₂ : ℝ} (hz : 0 ≤ z)
    (hP : 0 < P) (hD : 0 ≤ D₁) (hDD : D₁ ≤ D₂) :
    loadTarget z P g D₂ ≤ loadTarget z P g D₁ := by
  apply max_le_max_right
  exact sub_le_sub_right (div_le_div_of_nonneg_left hz (by linarith) (by linarith)) g

theorem load_target_strict_iff {z P g D₁ D₂ : ℝ}
    (hP : 0 < P) (hg : 0 ≤ g) (hD : 0 ≤ D₁) (hDD : D₁ ≤ D₂) :
    loadTarget z P g D₂ < loadTarget z P g D₁ ↔
      D₁ < D₂ ∧ 0 < loadTarget z P g D₁ := by
  have h1 : 0 < P + D₁ := by linarith
  have h2 : 0 < P + D₂ := by linarith
  constructor
  · intro h
    refine ⟨?_, (le_max_right _ _).trans_lt h⟩
    exact lt_of_le_of_ne hDD (fun he ↦ by simp only [he, lt_self_iff_false] at h)
  · rintro ⟨hdd, ha⟩
    have hpos : 0 < z / (P + D₁) - g := (lt_max_iff.mp ha).resolve_right (lt_irrefl _)
    have hz' : 0 < z := ((div_pos_iff.mp (by linarith : 0 < z / (P + D₁))).resolve_right
      (fun h ↦ (not_lt_of_ge h1.le) h.2)).1
    have hr : z / (P + D₂) - g < z / (P + D₁) - g :=
      sub_lt_sub_right (div_lt_div_of_pos_left hz' h1 (by linarith)) g
    unfold loadTarget
    rw [max_eq_left hpos.le]
    exact max_lt hr hpos

theorem load_target_zero {z P g D : ℝ} (hP : 0 < P) (hg : 0 < g)
    (hD : 0 ≤ D) (hfloor : z / g - P ≤ D) : loadTarget z P g D = 0 := by
  apply max_eq_right
  have hd : 0 < P + D := by linarith
  have hz : z ≤ (P + D) * g := (div_le_iff₀ hg).mp (by linarith)
  exact sub_nonpos.mpr ((div_le_iff₀ hd).mpr (by nlinarith))

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Unit → ℝ≥0 → Ω → ℝ}

/-- R8 at fixed own support and fixed noise: ordered loads give ordered
finite means and inverse means, with strictness exactly when clipping
actually lowers the target. Both full crossing events use the same driver.
The exact extra waiting price is the difference of R7's evaluated means. -/
def FixedSupportOrder (hB : BrownianFiltration μ ℱ B) (ν : ℝ≥0)
    (χ : ℝ) (H : ℝ≥0) (x α z P g D₁ D₂ : ℝ) : Prop :=
    let a₁ := loadTarget z P g D₁
    let a₂ := loadTarget z P g D₂
    let m₁ := ouMeanPotential ν χ a₁ α x
    let m₂ := ouMeanPotential ν χ a₂ α x
    a₂ ≤ a₁ ∧ m₁ ≤ m₂ ∧
      (m₁ < m₂ ↔ D₁ < D₂ ∧ 0 < a₁) ∧
      m₂⁻¹ ≤ m₁⁻¹ ∧ (m₂⁻¹ < m₁⁻¹ ↔ D₁ < D₂ ∧ 0 < a₁) ∧
      heldEvent hB ν χ H x α a₂ ⊆ heldEvent hB ν χ H x α a₁ ∧
      heldPassage hB ν χ H x α a₂ ≤ heldPassage hB ν χ H x α a₁ ∧
      (heldPassage hB ν χ H x α a₂ < heldPassage hB ν χ H x α a₁ ↔
        D₁ < D₂ ∧ 0 < a₁) ∧
      0 ≤ m₂ - m₁ ∧ (0 < m₂ - m₁ ↔ D₁ < D₂ ∧ 0 < a₁)

theorem fixed_support_order (hB : BrownianFiltration μ ℱ B)
    {ν : ℝ≥0} (hν : 0 < ν) {χ : ℝ} (hχ : 0 < χ)
    {H : ℝ≥0} (hH : 0 < H) {x α z P g D₁ D₂ : ℝ}
    (hx : 0 ≤ x) (ha : x < α) (hz : 0 ≤ z) (hP : 0 < P)
    (hg : 0 ≤ g) (hD : 0 ≤ D₁) (hDD : D₁ ≤ D₂) :
    FixedSupportOrder hB ν χ H x α z P g D₁ D₂ := by
  have ht := load_target_order hz hP hD hDD (g := g)
  have hs := load_target_strict_iff hP hg hD hDD (z := z)
  have hm₁ := passage_mean_positive (ν := (ν : ℝ)) (T := loadTarget z P g D₁)
    hχ.ne' hx ha
  have hm₂ := passage_mean_positive (ν := (ν : ℝ)) (T := loadTarget z P g D₂)
    hχ.ne' hx ha
  have hm : ouMeanPotential ν χ (loadTarget z P g D₁) α x ≤
      ouMeanPotential ν χ (loadTarget z P g D₂) α x := by
    rcases ht.eq_or_lt with h | h
    · rw [h]
    · exact (passage_mean_strict_target hν hχ.ne' h hx ha).le
  have hms : ouMeanPotential ν χ (loadTarget z P g D₁) α x <
      ouMeanPotential ν χ (loadTarget z P g D₂) α x ↔
      D₁ < D₂ ∧ 0 < loadTarget z P g D₁ := by
    rw [← hs]
    constructor
    · intro h
      exact lt_of_le_of_ne ht (fun he ↦ by simp only [he, lt_self_iff_false] at h)
    · intro h
      exact passage_mean_strict_target hν hχ.ne' h hx ha
  have hp := heldPassage_strictMono hB hν hχ hH hx ha
  exact ⟨ht, hm, hms, (inv_le_inv₀ hm₂ hm₁).mpr hm,
    (inv_lt_inv₀ hm₂ hm₁).trans hms,
    heldEvent_mono hB ν χ H hx α ht, hp.monotone ht, hp.lt_iff_lt.trans hs,
    sub_nonneg.mpr hm, sub_pos.trans hms⟩

omit [IsProbabilityMeasure μ] in
/-- The positive floor is attained exactly on the zero-target plateau.
Every larger load then has the same complete reflected passage event and
the same finite R7 mean. If own support is zero, this holds for every load. -/
theorem fixed_support_floor (hB : BrownianFiltration μ ℱ B) (ν : ℝ≥0)
    {χ x α z P g D : ℝ} (hχ : χ ≠ 0) (hx : 0 ≤ x) (ha : x < α)
    (hP : 0 < P) (hg : 0 < g) (hD : 0 ≤ D) (hfloor : z / g - P ≤ D) :
    loadTarget z P g D = 0 ∧
    0 < ouMeanPotential ν χ 0 α x ∧ 0 < (ouMeanPotential ν χ 0 α x)⁻¹ ∧
    (∀ D' : ℝ, D ≤ D' →
      loadTarget z P g D' = 0 ∧
      ouMeanPotential ν χ (loadTarget z P g D') α x = ouMeanPotential ν χ 0 α x ∧
      ∀ H : ℝ≥0, heldEvent hB ν χ H x α (loadTarget z P g D') =
        heldEvent hB ν χ H x α 0) ∧
    (z = 0 → ∀ D' : ℝ, 0 ≤ D' → loadTarget z P g D' = 0) := by
  have hm := passage_mean_positive (ν := (ν : ℝ)) (T := (0 : ℝ)) hχ hx ha
  refine ⟨load_target_zero hP hg hD hfloor, hm, inv_pos.mpr hm, ?_, ?_⟩
  · intro D' hD'
    have he := load_target_zero hP hg (hD.trans hD') (hfloor.trans hD')
    exact ⟨he, by rw [he], fun H ↦ by rw [he]⟩
  · intro hz D' hD'
    unfold loadTarget
    simp only [hz, zero_div, zero_sub]
    exact max_eq_right (by linarith)

end
end MindFormal.CompanionSearch
