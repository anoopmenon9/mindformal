import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic
set_option linter.style.header false

/-! Complete-denominator endpoint algebra. The unclipped and clipped tests
are separate; a probability identity does not supply either response. -/
namespace MindFormal.ConditionalNewsChain
noncomputable section
open scoped BigOperators
variable {C : Type*} [Fintype C]

def fullPool (σ : ℝ) (Z : C → ℝ) : ℝ := σ + ∑ j, Z j
def endpointRead (σ g χ : ℝ) (Z : C → ℝ) (i : C) : ℝ :=
  max (Z i / fullPool σ Z - g) 0 / χ

theorem pool_increment (σ σ' : ℝ) (Z Z' : C → ℝ) :
    fullPool σ' Z' - fullPool σ Z = σ' - σ + ∑ j, (Z' j - Z j) := by
  simp only [fullPool, Finset.sum_sub_distrib]
  ring

theorem endpoint_positive (σ g χ : ℝ) (Z : C → ℝ) (i : C)
    (ha : 0 ≤ Z i / fullPool σ Z - g) :
    endpointRead σ g χ Z i = (Z i / fullPool σ Z - g) / χ := by
  rw [endpointRead, max_eq_left ha]

def endpointObstruction (σ σ' g χ : ℝ) (Z Z' : C → ℝ) (i : C)
    (pminus pplus : ℝ) : ℝ :=
  (endpointRead σ g χ Z i - pminus) + pminus - pplus +
    ((Z' i - Z i) - (g + χ * endpointRead σ g χ Z i) *
      (fullPool σ' Z' - fullPool σ Z)) /
      (χ * (fullPool σ Z + (fullPool σ' Z' - fullPool σ Z)))

/-- U16 includes the actual entering bias, not an assumed calibrated start. -/
theorem endpoint_error (σ σ' g χ : ℝ) (hχ : χ ≠ 0) (Z Z' : C → ℝ) (i : C)
    (hP : fullPool σ Z ≠ 0) (hP' : fullPool σ' Z' ≠ 0)
    (hactive : 0 ≤ Z i / fullPool σ Z - g)
    (hactive' : 0 ≤ Z' i / fullPool σ' Z' - g) (pminus pplus : ℝ) :
    endpointRead σ' g χ Z' i - pplus =
      endpointObstruction σ σ' g χ Z Z' i pminus pplus := by
  unfold endpointObstruction
  rw [endpoint_positive σ g χ Z i hactive, endpoint_positive σ' g χ Z' i hactive']
  rw [show fullPool σ Z + (fullPool σ' Z' - fullPool σ Z) = fullPool σ' Z' by ring]
  field_simp
  ring

theorem endpoint_match_iff (σ σ' g χ : ℝ) (hχ : χ ≠ 0) (Z Z' : C → ℝ) (i : C)
    (hP : fullPool σ Z ≠ 0) (hP' : fullPool σ' Z' ≠ 0)
    (hactive : 0 ≤ Z i / fullPool σ Z - g)
    (hactive' : 0 ≤ Z' i / fullPool σ' Z' - g) (pminus pplus : ℝ) :
    endpointRead σ' g χ Z' i = pplus ↔
      endpointObstruction σ σ' g χ Z Z' i pminus pplus = 0 := by
  rw [← endpoint_error σ σ' g χ hχ Z Z' i hP hP' hactive hactive' pminus pplus]
  exact sub_eq_zero.symm

/-- The unsimplified clipped test remains valid at branch crossings and at
zero target, and keeps the same complete support/pool increments. -/
theorem clipped_match_iff (σ σ' g χ : ℝ) (hχ : χ ≠ 0) (Z Z' : C → ℝ)
    (i : C) (pplus : ℝ) : endpointRead σ' g χ Z' i = pplus ↔
      max ((Z i + (Z' i - Z i)) /
        (fullPool σ Z + (fullPool σ' Z' - fullPool σ Z)) - g) 0 = χ * pplus := by
  rw [show Z i + (Z' i - Z i) = Z' i by ring,
    show fullPool σ Z + (fullPool σ' Z' - fullPool σ Z) = fullPool σ' Z' by ring]
  unfold endpointRead
  rw [div_eq_iff hχ, mul_comm pplus χ]

theorem entering_error_identity (ν target start H χ p : ℝ) (hχ : χ ≠ 0) :
    (target + (start - target) * Real.exp (-ν * H)) / χ - p =
      Real.exp (-ν * H) * (start / χ - p) +
        (1 - Real.exp (-ν * H)) * (target / χ - p) := by
  field_simp
  ring

theorem read_error {actual reference E χ : ℝ} (hχ : 0 < χ)
    (he : |actual - reference| ≤ E) : |actual / χ - reference / χ| ≤ E / χ := by
  rw [← sub_div, abs_div, abs_of_pos hχ]
  exact div_le_div_of_nonneg_right he hχ.le

theorem read_error_total {actual reference E χ p : ℝ} (hχ : 0 < χ)
    (he : |actual - reference| ≤ E) :
    |actual / χ - p| ≤ |reference / χ - p| + E / χ := by
  calc
    |actual / χ - p| = |(reference / χ - p) + (actual / χ - reference / χ)| := by
      congr 1; ring
    _ ≤ |reference / χ - p| + |actual / χ - reference / χ| := abs_add_le _ _
    _ ≤ |reference / χ - p| + E / χ := add_le_add le_rfl (read_error hχ he)

theorem read_error_lower {actual reference E χ p : ℝ} (hχ : 0 < χ)
    (he : |actual - reference| ≤ E) :
    |reference / χ - p| - E / χ ≤ |actual / χ - p| := by
  have hh : |reference / χ - p| ≤
      |actual / χ - p| + |actual / χ - reference / χ| := by
    calc
      _ = |(actual / χ - p) - (actual / χ - reference / χ)| := by
        congr 1; ring
      _ ≤ _ := by
        simpa only [sub_zero, zero_sub, abs_neg] using
          abs_sub_le (actual / χ - p) 0 (actual / χ - reference / χ)
  linarith [read_error hχ he]

theorem read_error_sign {actual reference E χ p : ℝ} (hχ : 0 < χ)
    (he : |actual - reference| ≤ E) (hmargin : E / χ < |reference / χ - p|) :
    (0 < actual / χ - p ↔ 0 < reference / χ - p) ∧
      (actual / χ - p < 0 ↔ reference / χ - p < 0) := by
  have hb := abs_le.mp (read_error hχ he)
  rcases lt_trichotomy (reference / χ - p) 0 with h | h | h
  · rw [abs_of_neg h] at hmargin
    have ha : actual / χ - p < 0 := by linarith [hb.2]
    exact ⟨iff_of_false (not_lt_of_ge ha.le) (not_lt_of_ge h.le), iff_of_true ha h⟩
  · rw [h, abs_zero] at hmargin
    have hn := (read_error hχ he).trans_lt hmargin
    exact False.elim (not_lt_of_ge (abs_nonneg _) hn)
  · rw [abs_of_pos h] at hmargin
    have ha : 0 < actual / χ - p := by linarith [hb.1]
    exact ⟨iff_of_true ha h, iff_of_false (not_lt_of_ge ha.le) (not_lt_of_ge h.le)⟩

end
end MindFormal.ConditionalNewsChain
