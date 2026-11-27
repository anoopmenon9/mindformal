import MindFormal.Example.A595Carried.CycleNoise
import MindFormal.Run.A595Carried.SignedVariation

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.Cycle
noncomputable section
open Set MeasureTheory
open scoped NNReal

abbrev SignedRows := (Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)

def signedRow : SignedRows → Coord
  | .inl (i,j) => .inl (i,j)
  | .inr (i,b) => .inr (.inr (.inl (i,b,())))

theorem signed_row_square (ε : ℝ) (d : SignedRows) :
    loadNormSq (PageFamily.matrix ε (signedRow d))=ε^2 := by
  rcases d with ⟨i,j⟩ | ⟨i,b⟩
  · exact row_square ε (.inl (.inl (i,j)))
  · exact row_square ε (.inr (i,b))

/-- None of the eight signed W/v coordinates is pathwise constant on any
nondegenerate interval of the actual finite run. -/
theorem signed_no_flat {Ω : Type*} [MeasurableSpace Ω]
    (B : EquationGround Ω Coord) (hB : CompletedEquationGround B)
    {ε : ℝ} (hε : 0<ε) (H : ℝ≥0) :
    ∀ᵐ z ∂B.μ,∀ d : SignedRows,∀ u v : ℝ≥0,u<v → v≤ H →
      ∀ χ : ℝ,¬∀ t∈Icc u v,
        ((experiment B hB ε hε H).supportHistory z).state t (signedRow d)=χ := by
  apply ae_all_iff.mpr
  intro d
  have hc : mindFloor (signedRow d)=false := by
    rcases d with ⟨i,j⟩ | ⟨i,b⟩ <;> rfl
  have ha : 0<loadNormSq ((constantNoise ε).matrix (signedRow d)) := by
    rw [show (constantNoise ε).matrix=PageFamily.matrix ε from rfl,signed_row_square]
    exact sq_pos_of_pos hε
  have hh : (experiment B hB ε hε H).horizon=H := by
    simp [experiment,episodeExperiment,EpisodeCalendar.boundary]
  have hμ : (experiment B hB ε hε H).ground.μ=B.μ := rfl
  simpa only [signedCoordinate,hh,hμ] using
    signed_coordinate_no_flat_intervals (experiment B hB ε hε H)
      (constantNoise ε) (signedRow d) hc ha

end
end MindFormal.A595Carried.Cycle
