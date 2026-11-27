import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic

set_option linter.style.header false

namespace MindFormal.AstraCarried
noncomputable section

/-- One strict precision budget for a finite battery, including an
empty index set. It is chosen after the individual strict margins. -/
theorem finite_positive_min {I : Type*} [Finite I] (f : I → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i, δ ≤ f i := by
  classical
  let := Fintype.ofFinite I
  have hs (s : Finset I) : ∃ δ : ℝ, 0 < δ ∧ ∀ i ∈ s, δ ≤ f i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,zero_lt_one,by simp⟩
    | @insert a s ha ih =>
      obtain ⟨δ,hδ,hbound⟩ := ih
      refine ⟨min δ (f a),lt_min hδ (hf a),?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hbound i hi)
  obtain ⟨δ,hδ,hbound⟩ := hs Finset.univ
  exact ⟨δ,hδ,fun i ↦ hbound i (Finset.mem_univ i)⟩

end
end MindFormal.AstraCarried
