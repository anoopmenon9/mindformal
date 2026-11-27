import Mathlib
set_option linter.style.header false

/-! Scalar identities for one fixed read unit and a complete positive pool. -/
namespace MindFormal.DescriptionWeightsAlgebra
noncomputable section

def read (χ g z P : ℝ) : ℝ := max (z / P - g) 0 / χ

theorem read_active {χ g z P : ℝ} (ha : 0 ≤ z / P - g) :
    read χ g z P = (z / P - g) / χ := by
  simp only [read, max_eq_left ha]

theorem read_calibration {χ g z P p : ℝ} (hχ : 0 < χ) (hP : 0 < P)
    (hp : 0 < p) : read χ g z P = p ↔ z = P * (g + χ * p) := by
  rw [read, div_eq_iff hχ.ne']
  constructor
  · intro h
    have ha : 0 < z / P - g := by
      by_contra hn
      rw [max_eq_right (le_of_not_gt hn)] at h
      nlinarith
    rw [max_eq_left ha.le] at h
    have hz : z / P = g + χ * p := by nlinarith
    exact (div_eq_iff hP.ne').mp hz |>.trans (by ring)
  · intro h
    rw [h, mul_div_cancel_left₀ _ hP.ne', max_eq_left (by nlinarith)]
    ring

theorem read_zero {χ g z P : ℝ} (hχ : 0 < χ) (hP : 0 < P) :
    read χ g z P = 0 ↔ z ≤ g * P := by
  simp only [read, div_eq_zero_iff, hχ.ne', or_false, max_eq_right_iff]
  rw [sub_nonpos, div_le_iff₀ hP]

theorem read_gt {χ g z P p : ℝ} (hχ : 0 < χ) (hP : 0 < P)
    (hp : 0 ≤ p) : p < read χ g z P ↔ P * (g + χ * p) < z := by
  rw [read, lt_div_iff₀ hχ, lt_max_iff]
  have hn : ¬p * χ < 0 := not_lt.mpr (mul_nonneg hp hχ.le)
  rw [or_iff_left hn]
  have h : p * χ < z / P - g ↔ g + χ * p < z / P := by constructor <;> intro h <;> nlinarith
  rw [h, lt_div_iff₀ hP]
  constructor <;> intro h <;> nlinarith

theorem read_lt {χ g z P p : ℝ} (hχ : 0 < χ) (hP : 0 < P)
    (hp : 0 < p) : read χ g z P < p ↔ z < P * (g + χ * p) := by
  rw [read, div_lt_iff₀ hχ, max_lt_iff]
  have h : z / P - g < p * χ ↔ z / P < g + χ * p := by constructor <;> intro h <;> nlinarith
  rw [h, div_lt_iff₀ hP, and_iff_left (mul_pos hp hχ)]
  constructor <;> intro h <;> nlinarith

theorem read_nonneg {χ g z P : ℝ} (hχ : 0 < χ) : 0 ≤ read χ g z P :=
  div_nonneg (le_max_right _ _) hχ.le

theorem residual_identity {χ g P₀ Δs z₀ Δi p : ℝ}
    (hP : P₀ + Δs ≠ 0) (hcal : z₀ = P₀ * (g + χ * p)) :
    read χ g (z₀ + Δi) (P₀ + Δs) =
      max (χ * p + (Δi - (g + χ * p) * Δs) / (P₀ + Δs)) 0 / χ := by
  unfold read
  congr 2
  rw [hcal]
  field_simp
  ring

theorem residual_tests {χ g P₀ Δs z₀ Δi p : ℝ}
    (hχ : 0 < χ) (hP : 0 < P₀ + Δs)
    (hcal : z₀ = P₀ * (g + χ * p)) :
    (0 < p →
      (p < read χ g (z₀ + Δi) (P₀ + Δs) ↔ (g + χ * p) * Δs < Δi) ∧
      (read χ g (z₀ + Δi) (P₀ + Δs) < p ↔ Δi < (g + χ * p) * Δs)) ∧
    (p = 0 →
      (0 < read χ g (z₀ + Δi) (P₀ + Δs) ↔ g * Δs < Δi) ∧
      (read χ g (z₀ + Δi) (P₀ + Δs) = 0 ↔ Δi ≤ g * Δs)) := by
  constructor
  · intro hp
    rw [read_gt hχ hP hp.le, read_lt hχ hP hp, hcal]
    constructor <;> constructor <;> intro h <;> nlinarith
  · intro hp
    subst p
    rw [read_gt hχ hP le_rfl, read_zero hχ hP, hcal]
    simp only [mul_zero, add_zero]
    constructor <;> constructor <;> intro h <;> nlinarith

theorem active_residual {χ g P₀ Δs z₀ Δi p : ℝ}
    (hχ : χ ≠ 0) (hP : P₀ + Δs ≠ 0)
    (hcal : z₀ = P₀ * (g + χ * p))
    (ha : 0 ≤ (z₀ + Δi) / (P₀ + Δs) - g) :
    read χ g (z₀ + Δi) (P₀ + Δs) - p =
      (Δi - (g + χ * p) * Δs) / (χ * (P₀ + Δs)) := by
  rw [read_active ha, hcal]
  field_simp
  ring

theorem read_margin {a target p e : ℝ} (he : |a - target| ≤ e) :
    (e < target - p → p < a) ∧ (e < p - target → a < p) := by
  have h := abs_le.mp he
  constructor <;> intro hm <;> linarith

theorem field_difference {χ g z P dz dP : ℝ} (hχ : χ ≠ 0)
    (hP : P ≠ 0) (hP' : P + dP ≠ 0)
    (ha : 0 ≤ z / P - g) (hb : 0 ≤ (z + dz) / (P + dP) - g) :
    read χ g (z + dz) (P + dP) - read χ g z P =
      (P * dz - z * dP) / (χ * P * (P + dP)) := by
  rw [read_active ha, read_active hb]
  field_simp
  ring

end
end MindFormal.DescriptionWeightsAlgebra
