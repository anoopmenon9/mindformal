import MindFormal.Chapters.Ch12.CalibrationScale.Residual
set_option linter.style.header false

namespace MindFormal.CalibrationScale
noncomputable section
open scoped BigOperators
variable {A B : Type*} [Fintype A] [Fintype B]

/-- The named positive atoms and every other content form one complete
catalogue. Zero-probability atoms belong to the latter summand for the
positive-atom solve, and their supports remain in its actual load. -/
structure CompleteSettledConclusions (χ g σ : ℝ) (p : A → ℝ) (Z x : A ⊕ B → ℝ) : Prop where
  complete_pool : pool σ Z = pool (σ + ∑ b, Z (.inr b)) (fun a ↦ Z (.inl a))
  named : SettledConclusions χ g (σ + ∑ b, Z (.inr b)) p (fun a ↦ Z (.inl a))
  activity_read : ∀ a, x (.inl a) / χ =
    normalizedTarget (σ + ∑ b, Z (.inr b)) g (fun a ↦ Z (.inl a)) a / χ
  full_clipped : ∀ a, x (.inl a) / χ - p a =
    max (χ * p a + residualNumerator χ g (σ + ∑ b, Z (.inr b)) p (fun a ↦ Z (.inl a)) a /
      (benchmarkPool (A := A) χ g (σ + ∑ b, Z (.inr b)) +
        ∑ j, supportDelta χ g (σ + ∑ b, Z (.inr b)) p (fun a ↦ Z (.inl a)) j)) 0 / χ - p a
  full_active : ∀ a, 0 < Z (.inl a) / pool σ Z - g → x (.inl a) / χ - p a =
    residualNumerator χ g (σ + ∑ b, Z (.inr b)) p (fun a ↦ Z (.inl a)) a / (χ * pool σ Z)
  full_calibration_iff : (∀ a, x (.inl a) / χ = p a) ↔
    ∀ a, supportDelta χ g (σ + ∑ b, Z (.inr b)) p (fun a ↦ Z (.inl a)) a = 0
  zero_cutoffs : ∀ b, x (.inr b) / χ = 0 ↔ Z (.inr b) / pool σ Z ≤ g
  recurrent : ∀ (D R D' R' x₀ x₁ : A ⊕ B → ℝ) (W W' : (A ⊕ B) → (A ⊕ B) → ℝ) i,
    rawInput D' R' W' x₁ i - rawInput D R W x₀ i = D' i - D i + (R' i - R i) +
      ∑ j, ((W' i j - W i j) * x₀ j + W i j * (x₁ j - x₀ j) +
        (W' i j - W i j) * (x₁ j - x₀ j))
  transformed_support : ∀ (ψ : ℝ → ℝ) (D R D' R' x₀ x₁ : A ⊕ B → ℝ)
      (W W' : (A ⊕ B) → (A ⊕ B) → ℝ) i,
    ψ (rawInput D' R' W' x₁ i) - ψ (rawInput D R W x₀ i) =
      ψ (rawInput D R W x₀ i + (D' i - D i + (R' i - R i) +
        ∑ j, ((W' i j - W i j) * x₀ j + W i j * (x₁ j - x₀ j) +
          (W' i j - W i j) * (x₁ j - x₀ j)))) - ψ (rawInput D R W x₀ i)
  transformed_pool : ∀ (σ' : ℝ) (ψ : ℝ → ℝ) (D R D' R' x₀ x₁ : A ⊕ B → ℝ)
      (W W' : (A ⊕ B) → (A ⊕ B) → ℝ),
    pool σ' (fun i ↦ ψ (rawInput D' R' W' x₁ i)) -
      pool σ (fun i ↦ ψ (rawInput D R W x₀ i)) =
      σ' - σ + ∑ i, (ψ (rawInput D' R' W' x₁ i) - ψ (rawInput D R W x₀ i))

theorem complete_settled_conclusions {χ g σ : ℝ} (hχ : 0 < χ) (hg : 0 ≤ g)
    (p : A → ℝ) (Z x : A ⊕ B → ℝ) (hp : ∑ a, p a = 1) (hpos : ∀ a, 0 < p a)
    (hZ : ∀ i, 0 ≤ Z i) (hL : 0 < σ + ∑ b, Z (.inr b))
    (hcap : χ + (Fintype.card A : ℝ) * g < 1)
    (hsettled : ∀ i, x i = normalizedTarget σ g Z i) :
    CompleteSettledConclusions χ g σ p Z x := by
  have hpool := complete_pool_split σ Z
  have hs := settled_conclusions hχ hg hL p (fun a ↦ Z (.inl a)) hp hpos
    (fun a ↦ hZ (.inl a)) hcap
  have hr : ∀ a, x (.inl a) / χ =
      normalizedTarget (σ + ∑ b, Z (.inr b)) g (fun a ↦ Z (.inl a)) a / χ := by
    intro a
    rw [hsettled]
    simp only [normalizedTarget, hpool]
  refine ⟨hpool, hs, hr, ?_, ?_, ?_, ?_, recurrent_input_change, ?_, ?_⟩
  · intro a
    rw [hr]
    exact hs.clipped a
  · intro a ha
    rw [hr, hpool]
    apply hs.active a
    rwa [hpool] at ha
  · simpa only [hr] using hs.calibration_iff
  · intro b
    rw [hsettled]
    exact zero_probability_cutoff hχ Z (.inr b)
  · intro ψ D R D' R' x₀ x₁ W W' i
    have he := recurrent_input_change D R D' R' x₀ x₁ W W' i
    have hx : rawInput D' R' W' x₁ i = rawInput D R W x₀ i +
        (D' i - D i + (R' i - R i) +
          ∑ j, ((W' i j - W i j) * x₀ j + W i j * (x₁ j - x₀ j) +
            (W' i j - W i j) * (x₁ j - x₀ j))) := by linarith
    rw [hx]
  · exact fun σ' ψ D R D' R' x₀ x₁ W W' ↦
      transformed_pool_change σ σ' ψ D R D' R' x₀ x₁ W W'

end
end MindFormal.CalibrationScale
