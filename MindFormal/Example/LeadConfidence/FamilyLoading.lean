import MindFormal.Example.LeadConfidence.Experiment
import MindFormal.Example.LeadConfidence.Coordinates
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
namespace MindFormal.LeadConfidence
noncomputable section
open scoped BigOperators

/-- Every charged row has its own positive auxiliary source; the two answer
residuals vanish after subtracting their shared, retained contrast source. -/
def auxiliarySize (ρ : ℝ) : InnovationIndex 6 2 Unit → ℝ :=
  Sum.elim (fun _ ↦ ρ) (fun i ↦ if i=0 ∨ i=1 then 0 else ρ)

theorem family_loading_residual (υ ρ : ℚ) (c : InnovationIndex 6 2 Unit) (j : LC) :
    (loading υ ρ (innovationCoord c) j : ℝ)-
      contrastLoading 0 1 (.inr (.inl 0)) (υ:ℝ) c j =
    if j=innovationCoord c then auxiliarySize ρ c else 0 := by
  classical
  rcases c with (⟨i,k⟩ | ⟨i,b,t⟩) | i
  · simp [innovationCoord,writerCoord,loading,contrastLoading,auxiliarySize] ; split_ifs <;> simp_all
  · simp [innovationCoord,writerCoord,loading,contrastLoading,auxiliarySize] ; split_ifs <;> simp_all
  · by_cases h0 : i=0
    · subst i
      simp [innovationCoord,loading,contrastLoading,auxiliarySize] ; split_ifs <;> simp_all
    · by_cases h1 : i=1
      · subst i
        by_cases hj : j=Sum.inr (Sum.inl (0:Fin 6))
        · simp [innovationCoord,loading,contrastLoading,hj]
        · simp [innovationCoord,loading,contrastLoading,auxiliarySize,hj]
      · simp [innovationCoord,loading,contrastLoading,auxiliarySize,h0,h1] ; split_ifs <;> simp_all

theorem family_loading_squares (υ ρ : ℚ) (c : InnovationIndex 6 2 Unit) :
    (∑ j : LC, ((loading υ ρ (innovationCoord c) j : ℝ)-
      contrastLoading 0 1 (.inr (.inl 0)) (υ:ℝ) c j)^2)=
        (auxiliarySize ρ c)^2 := by
  simp_rw [family_loading_residual]
  simp

end
end MindFormal.LeadConfidence
