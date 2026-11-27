import MindFormal.Tools.CalibrationScale.Sharp
set_option linter.style.header false

namespace MindFormal.CalibrationScale
noncomputable section

def binaryError (X Y p ρ : ℝ) : ℝ := max |ρ * X - p| |ρ * Y - (1 - p)|

theorem binary_battery (X Y p ρ : ℝ) :
    scaleError (fun b : Bool ↦ if b then X else Y)
      (fun b : Bool ↦ if b then p else 1 - p) ρ = binaryError X Y p ρ := by
  apply le_antisymm
  · apply finiteMax_le.mpr
    refine ⟨(abs_nonneg _).trans (le_max_left _ _), ?_⟩
    intro b
    cases b
    · exact le_max_right _ _
    · exact le_max_left _ _
  · apply max_le
    · exact le_finiteMax (fun b : Bool ↦ |ρ * (if b then X else Y) -
        (if b then p else 1 - p)|) true
    · exact le_finiteMax (fun b : Bool ↦ |ρ * (if b then X else Y) -
        (if b then p else 1 - p)|) false

/-- The binary ratio computes the best external unit; it does not redefine
the mind's activity read. Zero individual activities are included. -/
theorem binary_best {X Y p : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (ht : 0 < X + Y) :
    0 < 1 / (X + Y) ∧
      binaryError X Y p (1 / (X + Y)) = |X / (X + Y) - p| ∧
      ∀ ρ : ℝ, |X / (X + Y) - p| ≤ binaryError X Y p ρ := by
  have h1 : 1 / (X + Y) * X - p = X / (X + Y) - p := by ring
  have h2 : 1 / (X + Y) * Y - (1 - p) = -(X / (X + Y) - p) := by
    field_simp
    ring
  refine ⟨one_div_pos.mpr ht, ?_, fun ρ ↦ ?_⟩
  · simp only [binaryError, h1, h2, abs_neg, max_self]
  · have hn : X / (X + Y) - p =
        (Y * (ρ * X - p) - X * (ρ * Y - (1 - p))) / (X + Y) := by
      field_simp
      ring
    rw [hn, abs_div, abs_of_pos ht]
    apply (div_le_iff₀ ht).mpr
    calc
      |Y * (ρ * X - p) - X * (ρ * Y - (1 - p))| ≤
          |Y * (ρ * X - p)| + |X * (ρ * Y - (1 - p))| := abs_sub _ _
      _ = Y * |ρ * X - p| + X * |ρ * Y - (1 - p)| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hY, abs_of_nonneg hX]
      _ ≤ Y * binaryError X Y p ρ + X * binaryError X Y p ρ := add_le_add
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hY)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hX)
      _ = binaryError X Y p ρ * (X + Y) := by ring

theorem binary_sharp {X Y p : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (ht : 0 < X + Y)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    sharpError (fun b : Bool ↦ if b then X else Y)
      (fun b : Bool ↦ if b then p else 1 - p) = |X / (X + Y) - p| := by
  let XX : Bool → ℝ := fun b ↦ if b then X else Y
  let pp : Bool → ℝ := fun b ↦ if b then p else 1 - p
  have hXX : ∀ b, 0 ≤ XX b := by intro b; cases b <;> assumption
  have hpp : ∀ b, 0 ≤ pp b := by intro b; cases b <;> dsimp [pp] <;> linarith
  have hb := binary_best (p := p) hX hY ht
  have he : scaleError XX pp (1 / (X + Y)) = |X / (X + Y) - p| :=
    (binary_battery X Y p _).trans hb.2.1
  apply le_antisymm
  · exact (nonnegative_scale_feasible XX pp hXX hpp _).mp ⟨_, hb.1.le, he.le⟩
  · obtain ⟨ρ, _, hρ⟩ := closed_optimum XX pp hXX hpp
    rw [← hρ, binary_battery]
    exact hb.2.2 ρ

end
end MindFormal.CalibrationScale
