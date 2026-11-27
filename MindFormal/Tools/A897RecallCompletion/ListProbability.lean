import MindFormal.Tools.CompanionSearch.ListComparison
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.Independence.Basic

set_option linter.style.header false

/-! Source-specific probability arithmetic for twelve distinct correct words.
The native event implications must be established separately; this module
does not assume them in a whole clause tag. -/
set_option linter.style.longLine false

namespace MindFormal.A897RecallCompletion
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Apply to each actual conditional assignment law. Every failed noise,
attention, repetition or intrusion branch stays in the exceptional mass. -/
theorem list_cdf_sandwich (Z : Ω → ℝ) (F : ℝ → ℝ) (K p Δ ε : ℝ)
    (cdf : ∀ x, μ.real {ω | Z ω ≤ x} = F x)
    (recalled G : Set Ω) (hG : MeasurableSet G) (hp : 1 - ε ≤ μ.real G)
    (lower : ∀ ω ∈ G, Z ω ≤ K * p - Δ → ω ∈ recalled)
    (upper : ∀ ω ∈ G, ω ∈ recalled → Z ω ≤ K * p + Δ) :
    F (K * p - Δ) - ε ≤ μ.real recalled ∧
      μ.real recalled ≤ F (K * p + Δ) + ε := by
  have hg : μ.real Gᶜ ≤ ε := by
    rw [probReal_compl_eq_one_sub hG]
    linarith
  have hl : {ω | Z ω ≤ K * p - Δ} ⊆ recalled ∪ Gᶜ := by
    intro ω hz
    by_cases hw : ω ∈ G
    · exact Or.inl (lower ω hw hz)
    · exact Or.inr hw
  have hu : recalled ⊆ {ω | Z ω ≤ K * p + Δ} ∪ Gᶜ := by
    intro ω hr
    by_cases hw : ω ∈ G
    · exact Or.inl (upper ω hw hr)
    · exact Or.inr hw
  have hlo := (measureReal_mono (μ := μ) hl).trans (measureReal_union_le recalled Gᶜ)
  have hup := (measureReal_mono (μ := μ) hu).trans (measureReal_union_le {ω | Z ω ≤ K * p + Δ} Gᶜ)
  rw [cdf] at hlo hup
  exact ⟨by linarith, by linarith⟩

omit [IsProbabilityMeasure μ] in
/-- Independence of the initial preparation cutoff and exogenous point
assignment gives its exact CDF under any positive assignment fiber. -/
theorem assigned_cdf {P : Type*} [MeasurableSpace P] (Z : Ω → ℝ) (assigned : Ω → P)
    (hind : IndepFun Z assigned μ)
    (p : P) (hp : MeasurableSet ({p} : Set P)) (hpos : 0 < μ.real (assigned ⁻¹' {p}))
    (x : ℝ) :
    μ.real ({ω | Z ω ≤ x} ∩ assigned ⁻¹' {p}) / μ.real (assigned ⁻¹' {p}) =
      μ.real {ω | Z ω ≤ x} := by
  have he := hind.measure_inter_preimage_eq_mul (Iic x) {p} measurableSet_Iic hp
  have hr : μ.real ({ω | Z ω ≤ x} ∩ assigned ⁻¹' {p}) =
      μ.real {ω | Z ω ≤ x} * μ.real (assigned ⁻¹' {p}) := by
    change (μ (Z ⁻¹' Iic x ∩ assigned ⁻¹' {p})).toReal = _
    rw [he, ENNReal.toReal_mul]
    rfl
  rw [hr, mul_div_cancel_right₀ _ hpos.ne']

def twelveMean (f : Fin 12 → ℝ) : ℝ := (∑ j, f j) / 12

/-- Balanced point assignment averages positions with the literal 1/12
weights. The density/CDF prices remain per position, including all errors. -/
theorem twelve_probability_error (R F : Fin 12 → ℝ) (L Δ : Fin 12 → ℝ) (ε : ℝ)
    (h : ∀ j, |R j - F j| ≤ ε + L j * Δ j) :
    |twelveMean R - twelveMean F| ≤ ε + (∑ j, L j * Δ j) / 12 := by
  have hs : |∑ j, (R j - F j)| ≤ ∑ j, (ε + L j * Δ j) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ h j)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hs
  unfold twelveMean
  rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 12)]
  apply (div_le_div_of_nonneg_right hs (by norm_num : (0 : ℝ) ≤ 12)).trans
  exact le_of_eq (by ring)

theorem cdf_error_of_sandwich (R : ℝ) (F : ℝ → ℝ) (x Δ ε L : ℝ) (hΔ : 0 ≤ Δ)
    (lower : F (x - Δ) - ε ≤ R) (upper : R ≤ F (x + Δ) + ε)
    (density : ∀ u v, |F u - F v| ≤ L * |u - v|) :
    |R - F x| ≤ ε + L * Δ := by
  have hl := density (x - Δ) x
  have hu := density (x + Δ) x
  rw [show x - Δ - x = -Δ by ring, abs_neg, abs_of_nonneg hΔ] at hl
  rw [add_sub_cancel_left, abs_of_nonneg hΔ] at hu
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hl).1], by linarith [(abs_le.mp hu).2]⟩

theorem twelve_strict_category_gap (low high comparisonLow comparisonHigh E : ℝ)
    (hl : |low - comparisonLow| ≤ E) (hh : |high - comparisonHigh| ≤ E)
    (gap : 2 * E < comparisonHigh - comparisonLow) : low < high := by
  linarith [(abs_le.mp hl).2, (abs_le.mp hh).1]

end
end MindFormal.A897RecallCompletion
