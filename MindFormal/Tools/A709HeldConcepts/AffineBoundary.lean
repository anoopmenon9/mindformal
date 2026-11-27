import Mathlib
set_option linter.style.header false

namespace MindFormal.A709HeldConcepts
open Set

/-- Both slope orientations, domain restriction and the constant cases. -/
def AffineBoundaryRead (D : Set ℝ) (b : ℝ → ℝ) (d0 d1 : ℝ) : Prop :=
  (d1 ≠ 0 →
    (∀ z ∈ D, b z = 0 ↔ z = -d0 / d1) ∧
    ((-d0 / d1) ∈ D ↔ ∃ z ∈ D, b z = 0) ∧
    ((-d0 / d1) ∉ D → ∀ z ∈ D, b z ≠ 0) ∧
    (0 < d1 → ∀ z ∈ D, (0 < b z ↔ -d0 / d1 < z) ∧
      (b z < 0 ↔ z < -d0 / d1)) ∧
    (d1 < 0 → ∀ z ∈ D, (0 < b z ↔ z < -d0 / d1) ∧
      (b z < 0 ↔ -d0 / d1 < z))) ∧
  (d1 = 0 →
    (d0 = 0 → ∀ z ∈ D, b z = 0) ∧
    (0 < d0 → ∀ z ∈ D, 0 < b z) ∧
    (d0 < 0 → ∀ z ∈ D, b z < 0) ∧
    (d0 ≠ 0 → ¬ ∃ z ∈ D, b z = 0))

theorem affine_boundary_read (D : Set ℝ) (b : ℝ → ℝ) (d0 d1 : ℝ)
    (hp : ∀ z ∈ D, 0 < b z ↔ 0 < d0 + d1 * z)
    (hz : ∀ z ∈ D, b z = 0 ↔ d0 + d1 * z = 0)
    (hn : ∀ z ∈ D, b z < 0 ↔ d0 + d1 * z < 0) :
    AffineBoundaryRead D b d0 d1 := by
  constructor
  · intro h1
    have hr : d0 + d1 * (-d0 / d1) = 0 := by field_simp; ring
    have he z : d0 + d1 * z = 0 ↔ z = -d0 / d1 := by
      constructor
      · intro h
        apply (eq_div_iff h1).mpr
        nlinarith
      · rintro rfl
        exact hr
    have hzero z (h : z ∈ D) : b z = 0 ↔ z = -d0 / d1 := (hz z h).trans (he z)
    refine ⟨hzero, ?_, ?_, ?_, ?_⟩
    · constructor
      · intro h
        exact ⟨_, h, (hzero _ h).mpr rfl⟩
      · rintro ⟨z, hD, hb⟩
        rwa [← (hzero z hD).mp hb]
    · intro hout z hD hb
      exact hout ((hzero z hD).mp hb ▸ hD)
    · intro hpos z hD
      rw [hp z hD, hn z hD]
      constructor <;> constructor <;> intro h <;> nlinarith
    · intro hneg z hD
      rw [hp z hD, hn z hD]
      constructor <;> constructor <;> intro h <;> nlinarith
  · intro h1
    subst d1
    simp only [zero_mul, add_zero] at hp hz hn
    refine ⟨fun h z hD ↦ (hz z hD).mpr h,
      fun h z hD ↦ (hp z hD).mpr h, fun h z hD ↦ (hn z hD).mpr h, ?_⟩
    rintro h ⟨z, hD, hb⟩
    exact h ((hz z hD).mp hb)

end MindFormal.A709HeldConcepts
