import MindFormal.Tools.DescriptionWeightsAlgebra.Core
set_option linter.style.header false

namespace MindFormal.DescriptionWeightsAlgebra
noncomputable section

def intercept (χ g P K d : ℝ) : ℝ := (d - g * K) / (χ * (P + K))
def slope (P K : ℝ) : ℝ := P / (P + K)
def crossing (χ g K d : ℝ) : ℝ := (d / K - g) / χ

theorem affine_read {χ g P K d p : ℝ} (hχ : 0 < χ) (hP : P + K ≠ 0) :
    read χ g (P * (g + χ * p) + d) (P + K) =
      max (intercept χ g P K d + slope P K * p) 0 := by
  have he : (P * (g + χ * p) + d) / (P + K) / χ - g / χ =
      intercept χ g P K d + slope P K * p := by
    unfold intercept slope
    field_simp
    ring
  unfold read
  rw [← max_div_div_right hχ.le]
  simp only [zero_div, sub_div]
  rw [he]

theorem slope_bounds {P K : ℝ} (hP : 0 < P) (hK : 0 < K) :
    0 < slope P K ∧ slope P K < 1 := by
  have ht : 0 < P + K := by linarith
  exact ⟨div_pos hP ht, (div_lt_one ht).mpr (by linarith)⟩

theorem affine_crossing {A B : ℝ} (hB : 0 < B) (hB1 : B < 1)
    (hA : 0 < A) (hA1 : A < 1 - B) :
    0 < A / (1 - B) ∧ A / (1 - B) < 1 ∧
    (∀ p : ℝ, 0 < p → p < 1 →
      max (A + B * p) 0 = A + B * p ∧ 0 < A + B * p ∧ A + B * p < 1 ∧
      max (A + B * p) 0 - p = (1 - B) * (A / (1 - B) - p) ∧
      (max (A + B * p) 0 = p ↔ p = A / (1 - B)) ∧
      (p < max (A + B * p) 0 ↔ p < A / (1 - B)) ∧
      (max (A + B * p) 0 < p ↔ A / (1 - B) < p)) ∧
    ((max (A + B * (1 / 3 : ℝ)) 0 < 1 / 3 ∧
      max (A + B * (2 / 3 : ℝ)) 0 < 2 / 3) ↔ A / (1 - B) < 1 / 3) := by
  have hd : 0 < 1 - B := sub_pos.mpr hB1
  have hp0 := div_pos hA hd
  have hp1 : A / (1 - B) < 1 := (div_lt_one hd).mpr hA1
  have interior : ∀ p : ℝ, 0 < p → p < 1 →
      max (A + B * p) 0 = A + B * p ∧ 0 < A + B * p ∧ A + B * p < 1 ∧
      max (A + B * p) 0 - p = (1 - B) * (A / (1 - B) - p) ∧
      (max (A + B * p) 0 = p ↔ p = A / (1 - B)) ∧
      (p < max (A + B * p) 0 ↔ p < A / (1 - B)) ∧
      (max (A + B * p) 0 < p ↔ A / (1 - B) < p) := by
    intro p hp hp'
    have ha : 0 < A + B * p := by positivity
    rw [max_eq_left ha.le]
    refine ⟨rfl, ha, by nlinarith, ?_, ?_, ?_, ?_⟩
    · field_simp
      ring
    · rw [eq_div_iff hd.ne']
      constructor <;> intro h <;> nlinarith
    · rw [lt_div_iff₀ hd]
      constructor <;> intro h <;> nlinarith
    · rw [div_lt_iff₀ hd]
      constructor <;> intro h <;> nlinarith
  refine ⟨hp0, hp1, interior, ?_⟩
  rw [(interior (1 / 3) (by norm_num) (by norm_num)).2.2.2.2.2.2,
    (interior (2 / 3) (by norm_num) (by norm_num)).2.2.2.2.2.2]
  constructor
  · exact And.left
  · intro h
    exact ⟨h, by linarith⟩

theorem crossing_formula {χ g P K d : ℝ} (hχ : χ ≠ 0)
    (hK : K ≠ 0) (hP : P + K ≠ 0) :
    intercept χ g P K d / (1 - slope P K) = crossing χ g K d := by
  unfold intercept slope crossing
  field_simp [hχ, hK, hP]
  ring

theorem affine_other_branches {A B : ℝ} (hB : 0 < B) (hB1 : B < 1) :
    (A ≤ 0 →
      (∀ p : ℝ, 0 < p → max (A + B * p) 0 < p) ∧
      ∀ p : ℝ, p ≤ -A / B → max (A + B * p) 0 = 0) ∧
    (1 - B ≤ A → ∀ p : ℝ, 0 < p → p < 1 → p ≤ max (A + B * p) 0) := by
  constructor
  · intro hA
    constructor
    · intro p hp
      exact max_lt (by nlinarith) hp
    · intro p hp
      apply max_eq_right
      have h := (le_div_iff₀ hB).mp hp
      linarith
  · intro hA p hp hp'
    exact le_trans (by nlinarith) (le_max_left _ _)

theorem affine_pool_branches {χ g P d K p : ℝ} (hχ : 0 < χ)
    (hP : 0 < P) (hPK : 0 < P + K) :
    (K = 0 → 0 ≤ (P * (g + χ * p) + d) / P - g →
      read χ g (P * (g + χ * p) + d) P - p = d / (χ * P)) ∧
    (K < 0 → 1 < slope P K) := by
  constructor
  · intro hK ha
    subst K
    have h := active_residual (χ := χ) (g := g) (P₀ := P) (Δs := 0)
      (z₀ := P * (g + χ * p)) (Δi := d) (p := p)
      hχ.ne' (by simpa using hP.ne') rfl (by simpa using ha)
    simpa using h
  · intro hK
    exact (one_lt_div hPK).mpr (by linarith)

theorem complement_affine {χ g P K d p : ℝ} (hχ : χ ≠ 0)
    (hP : P + K ≠ 0) (ha : 0 ≤ intercept χ g P K d + slope P K * p)
    (hb : 0 ≤ intercept χ g P K d + slope P K * (1 - p)) :
    max (intercept χ g P K d + slope P K * p) 0 +
      max (intercept χ g P K d + slope P K * (1 - p)) 0 =
        2 * intercept χ g P K d + slope P K ∧
    1 - 2 * intercept χ g P K d - slope P K =
      ((2 * g + χ) * K - 2 * d) / (χ * (P + K)) := by
  rw [max_eq_left ha, max_eq_left hb]
  constructor
  · ring
  · unfold intercept slope
    field_simp
    ring

theorem complement_crossing {A B : ℝ} (hB : B < 1) :
    2 * A + B < 1 ↔ A / (1 - B) < 1 / 2 := by
  rw [div_lt_iff₀ (by linarith : 0 < 1 - B)]
  constructor <;> intro h <;> linarith

end
end MindFormal.DescriptionWeightsAlgebra
