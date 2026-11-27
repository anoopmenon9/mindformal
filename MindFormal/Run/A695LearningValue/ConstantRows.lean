import MindFormal.Run.A641Awareness.ConstantInnovation

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableScopeRepair
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- A fixed original loading identifies the complete native innovation
with its Brownian linear combination, after removing every localization. -/
theorem constant_coordinate (a : A)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a))
    (coeff : J → ℝ)
    (hc : ∀ z j, (E.observed.member a).amplitude z c j = coeff j) (H : ℝ≥0) :
    ∀ᵐ ω ∂μ, ∀ t ≤ H, CompleteProjection.coordinateInnovation E a c t ω =
      ∑ j, coeff j * (B j t ω - B j 0 ω) := by
  classical
  let b : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) → ℝ := Pi.single c 1
  have hb (f : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) → ℝ) :
      (∑ d, b d * f d) = f c := by
    rw [Finset.sum_eq_single c]
    · simp only [b, Pi.single_eq_same, one_mul]
    · intro d _ hd
      simp only [b, Pi.single_eq_of_ne hd, zero_mul]
    · intro hn
      exact (hn (Finset.mem_univ c)).elim
  have hi : CompleteProjection.innovation E a b = CompleteProjection.coordinateInnovation E a c := by
    funext t ω
    exact hb _
  have hl (z : ℝ≥0 × Ω) (j : J) : CompleteProjection.loading E a b z j = coeff j :=
    (hb _).trans (hc _ j)
  simpa only [hi] using A641Awareness.windows_constant
    (CompleteProjection.window E a b H) (CompleteProjection.window_covers E a b H) coeff hl

end
end MindFormal.A695LearningValue
