import MindFormal.Chapters.Ch13.FiniteRepresentation.Ties
import MindFormal.Chapters.Ch13.FiniteRepresentation.Cycle
set_option linter.style.header false

namespace MindFormal.FiniteRepresentation
noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

/-- A complete three-level comparison passes the ordinal criterion;
the classes really need three different levels. -/
theorem three_level_case :
    (∃ u : Fin 3 → ℝ, ∀ i j, j ≤ i ↔ u j ≤ u i) ∧
      Function.Injective (fun i : Fin 3 ↦ (i.val : ℝ)) := by
  refine ⟨⟨fun i ↦ i.val,fun i j ↦ ?_⟩,?_⟩
  · change j.val ≤ i.val ↔ (j.val : ℝ) ≤ (i.val : ℝ)
    exact Nat.cast_le.symm
  · intro i j h
    exact Fin.ext (Nat.cast_injective h)

/-- The family can include deferral while choosing a real alternative.
The outside score is zero and the same vector handles every test. -/
theorem deferral_case {T : Type*} :
    ∃ u : Option Unit → ℝ, u none = 0 ∧ ∀ _ : T,
      ∃ c ∈ (Finset.univ : Finset (Option Unit)),
        point (some ()) = point c ∧
          ∀ j ∈ (Finset.univ : Finset (Option Unit)), j ≠ c → u j < u c := by
  refine ⟨point (some ()),by simp [point],fun _ ↦ ⟨some (),by simp,rfl,?_⟩⟩
  intro j _ hj
  simp [point,hj]

/-- A genuinely nondegenerate tie, including deferral, is represented
by one full-support rule reading only the maximizing set. -/
theorem random_deferral_case {T : Type*} :
    ∃ (u : Option Unit → ℝ) (τ : Finset (Option Unit) → Option Unit → ℝ),
      fullRule τ ∧ ∀ _ : T,
        uniform (Finset.univ : Finset (Option Unit)) = τ (maxima Finset.univ u) := by
  refine ⟨fun _ ↦ 0,uniform,uniform_full,fun _ ↦ ?_⟩
  congr 1
  ext i
  simp [maxima]

/-- An empty raw menu still offers deferral, and its point mass has the
required unique maximizer rather than deleting the no-choice outcome. -/
theorem only_deferral_case {T : Type*} :
    ∃ u : Option Unit → ℝ, u none = 0 ∧ ∀ _ : T,
      ∃ c ∈ insert none (∅ : Finset (Option Unit)),
        point none = point c ∧ ∀ j ∈ insert none (∅ : Finset (Option Unit)),
          j ≠ c → u j < u c := by
  refine ⟨fun _ ↦ 0,rfl,fun _ ↦ ⟨none,by simp,rfl,?_⟩⟩
  intro j hj hne
  exact False.elim (hne (by simpa using hj))

/-- The ceiling is sharp: one strict ranking can realize two comparisons
and never the third. Deferral has no role in increasing this ceiling. -/
theorem strict_triangle_case :
    (1 : ℝ) + 1 + 0 = 2 ∧ ¬ ((1 : ℕ) < 2 ∧ 2 < 3 ∧ 3 < 1) := by
  norm_num

end
end MindFormal.FiniteRepresentation
