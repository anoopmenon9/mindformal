import MindFormal.Equations.SupportRead
set_option linter.style.header false

namespace MindFormal.SupportRead
noncomputable section
open scoped BigOperators
variable {C : Type*} [Fintype C]

/-- AS1.5: every finite set of targets supporting a positive awareness bar
pays its whole-pool share. This is a target budget, not a ceiling on noisy
aware membership. The strict floor keeps the total share below one. -/
theorem supported_target_budget (σ g bar : ℝ) (J : C → ℝ)
    (hσ : 0 < σ) (hJ : ∀ i, 0 ≤ J i) (hbar : 0 < bar)
    (S : Finset C) (hS : ∀ i ∈ S, bar ≤ normalizedTarget σ g J i) :
    (S.card : ℝ) * (bar + g) < 1 := by
  have hp := pool_pos σ J hσ hJ
  have hs (i : C) (hi : i ∈ S) : bar + g ≤ J i / pool σ J := by
    have h := hS i hi
    unfold normalizedTarget at h
    rcases le_max_iff.mp h with h | h
    · linarith
    · linarith
  calc
    (S.card : ℝ) * (bar + g) = ∑ _i ∈ S, (bar + g) := by simp [mul_add]
    _ ≤ ∑ i ∈ S, J i / pool σ J := Finset.sum_le_sum hs
    _ ≤ ∑ i, J i / pool σ J := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      intro i _ _
      exact div_nonneg (hJ i) hp.le
    _ < 1 := by
      rw [← Finset.sum_div, div_lt_one hp]
      unfold pool
      linarith

/-- The equivalent rival-load price at a positive bar below 1-g. -/
theorem rival_load_price {own other g bar : ℝ}
    (hp : 0 < own + other) (hbar : 0 < bar) (hcap : bar + g < 1) :
    bar ≤ max (own / (own + other) - g) 0 ↔
      ((bar + g) / (1 - bar - g)) * other ≤ own := by
  have hd : 0 < 1 - bar - g := by linarith
  have hclip : bar ≤ max (own / (own + other) - g) 0 ↔
      bar + g ≤ own / (own + other) := by
    rw [le_max_iff]
    constructor
    · rintro (h | h) <;> linarith
    · intro h
      exact Or.inl (by linarith)
  rw [hclip, le_div_iff₀ hp, div_mul_eq_mul_div, div_le_iff₀ hd]
  constructor <;> intro h <;> nlinarith

end
end MindFormal.SupportRead
