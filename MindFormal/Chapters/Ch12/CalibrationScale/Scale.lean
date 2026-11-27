import MindFormal.Tools.CalibrationScale.Binary
set_option linter.style.header false

namespace MindFormal.CalibrationScale
noncomputable section
variable {B : Type*} [Fintype B]

theorem interval_intersection (X p : B → ℝ) (hX : ∀ b, 0 ≤ X b)
    (hp : ∀ b, 0 ≤ p b) (ε : ℝ) :
    (∃ ρ, 0 ≤ ρ ∧ 0 ≤ ε ∧ (∀ b, X b = 0 → p b ≤ ε) ∧
      ∀ b, 0 < X b → (p b - ε) / X b ≤ ρ ∧ ρ ≤ (p b + ε) / X b) ↔
      sharpError X p ≤ ε := by
  rw [← nonnegative_scale_feasible X p hX hp]
  constructor
  · rintro ⟨ρ, hρ, hi⟩
    have he := (coordinate_intervals X p hX hp ρ ε).mpr hi
    exact ⟨ρ, hρ, finiteMax_le.mpr he⟩
  · rintro ⟨ρ, hρ, he⟩
    exact ⟨ρ, hρ, (coordinate_intervals X p hX hp ρ ε).mp (finiteMax_le.mp he)⟩

/-- Complete U13 conclusions at the given finite table. All maxima include
zero, so empty batteries and empty families of constrained pairs are literal
cases of the same formula. -/
structure ScaleConclusions (X p : B → ℝ) : Prop where
  nonnegative : 0 ≤ sharpError X p
  pairwise_criterion : ∀ ε, sharpError X p ≤ ε ↔
    0 ≤ ε ∧ (∀ b, X b = 0 → p b ≤ ε) ∧
      ∀ b c, |X c * p b - X b * p c| ≤ ε * (X b + X c)
  intervals : ∀ ρ ε, (0 ≤ ε ∧ ∀ b, |ρ * X b - p b| ≤ ε) ↔
    0 ≤ ε ∧ (∀ b, X b = 0 → p b ≤ ε) ∧
      ∀ b, 0 < X b → (p b - ε) / X b ≤ ρ ∧ ρ ≤ (p b + ε) / X b
  intersection_iff : ∀ ε,
    (∃ ρ, 0 ≤ ρ ∧ 0 ≤ ε ∧ (∀ b, X b = 0 → p b ≤ ε) ∧
      ∀ b, 0 < X b → (p b - ε) / X b ≤ ρ ∧ ρ ≤ (p b + ε) / X b) ↔ sharpError X p ≤ ε
  closed_optimizer : ∃ ρ, 0 ≤ ρ ∧ scaleError X p ρ = sharpError X p
  positive_infimum : sInf {e : ℝ | ∃ ρ, 0 < ρ ∧ scaleError X p ρ = e} = sharpError X p
  positive_approximation : ∀ η, 0 < η → ∃ ρ, 0 < ρ ∧ scaleError X p ρ < sharpError X p + η
  attainment_cases : (∃ ρ, 0 < ρ ∧ scaleError X p ρ = sharpError X p) ∨
    (scaleError X p 0 = sharpError X p ∧
      (∀ ρ, 0 ≤ ρ → (scaleError X p ρ = sharpError X p ↔ ρ = 0)) ∧
      ∀ ρ, 0 < ρ → sharpError X p < scaleError X p ρ)
  all_zero_activities : (∀ b, X b = 0) →
    sharpError X p = finiteMax p ∧ ∀ ρ, scaleError X p ρ = finiteMax p
  all_zero_targets : (∀ b, p b = 0) → sharpError X p = 0 ∧
    ((∃ ρ, 0 < ρ ∧ scaleError X p ρ = sharpError X p) ↔ ∀ b, X b = 0)
  empty_case : (∀ _ : B, False) → sharpError X p = 0 ∧ ∀ ρ, scaleError X p ρ = 0
  binary : ∀ X₁ X₂ q : ℝ, 0 ≤ X₁ → 0 ≤ X₂ → 0 < X₁ + X₂ → 0 ≤ q → q ≤ 1 →
    sharpError (fun b : Bool ↦ if b then X₁ else X₂)
      (fun b : Bool ↦ if b then q else 1 - q) = |X₁ / (X₁ + X₂) - q| ∧
    0 < 1 / (X₁ + X₂) ∧
      binaryError X₁ X₂ q (1 / (X₁ + X₂)) = |X₁ / (X₁ + X₂) - q| ∧
      ∀ ρ : ℝ, |X₁ / (X₁ + X₂) - q| ≤ binaryError X₁ X₂ q ρ

theorem scale_conclusions (X p : B → ℝ) (hX : ∀ b, 0 ≤ X b) (hp : ∀ b, 0 ≤ p b) :
    ScaleConclusions X p := by
  classical
  refine ⟨sharpError_nonneg X p, sharpError_le_iff X p hX, coordinate_intervals X p hX hp,
    interval_intersection X p hX hp, closed_optimum X p hX hp, positive_infimum X p hX hp,
    fun _ hη ↦ positive_approximation X p hX hp hη, ?_, zero_activities X p hp,
    zero_targets X p hX, ?_, ?_⟩
  · by_cases ha : ∃ ρ, 0 < ρ ∧ scaleError X p ρ = sharpError X p
    · exact Or.inl ha
    · have hl := limiting_only X p hX hp ha
      exact Or.inr ⟨hl.1, hl.2.1, hl.2.2.1⟩
  · intro h
    exact @empty_battery B _ X p ⟨h⟩
  · intro X₁ X₂ q h₁ h₂ ht hq hq1
    exact ⟨binary_sharp h₁ h₂ ht hq hq1, binary_best h₁ h₂ ht⟩

end
end MindFormal.CalibrationScale
