import MindFormal.Example.AstraCarried.Primitives
import MindFormal.Tools.AstraCarried.GaussianScale

set_option linter.style.header false

namespace MindFormal.AstraCarried
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
variable {N n : ℕ}
attribute [local instance] Classical.decEq Classical.propDecidable

theorem nonzero_row_variance (hn : 1 ≤ n) (P : Parameters) (e : ℝ)
    (c : CoordinateIndex (Fin N) n Unit Unit)
    (hc : (constantNoise N n hn P e).matrix c ≠ 0) :
    loadNormSq ((constantNoise N n hn P e).matrix c) = e ^ 2 := by
  rcases c with ij | (i | (iba | il))
  · simp [loadNormSq, constantNoise, loading, apply_ite, ite_pow]
  · simp [loadNormSq, constantNoise, loading, apply_ite, ite_pow]
  · simp [loadNormSq, constantNoise, loading, apply_ite, ite_pow]
  · exact False.elim (hc (by ext j; simp [constantNoise, loading]))

/-- A conservative full-state bill, retaining every signed W/v source.
The zero trace rows add only harmless slack to the cardinal bound. -/
theorem full_noise_price_le (hn : 1 ≤ n) (P : Parameters) (e b h : ℝ) :
    (∑ c ∈ Finset.univ.filter (fun c ↦ (constantNoise N n hn P e).matrix c ≠ 0),
      2 * Real.exp (-(b ^ 2 / (2 * loadNormSq ((constantNoise N n hn P e).matrix c) * h)))) ≤
      (2 * Fintype.card (CoordinateIndex (Fin N) n Unit Unit)) *
        Real.exp (-(b ^ 2 / (2 * e ^ 2 * h))) := by
  let S := Finset.univ.filter (fun c ↦ (constantNoise N n hn P e).matrix c ≠ 0)
  have he : (∑ c ∈ S, 2 * Real.exp
      (-(b ^ 2 / (2 * loadNormSq ((constantNoise N n hn P e).matrix c) * h)))) =
      ∑ _c ∈ S, 2 * Real.exp (-(b ^ 2 / (2 * e ^ 2 * h))) := by
    apply Finset.sum_congr rfl
    intro c hc
    rw [nonzero_row_variance hn P e c (Finset.mem_filter.mp hc).2]
  rw [he]
  calc
    _ ≤ ∑ _c : CoordinateIndex (Fin N) n Unit Unit,
        2 * Real.exp (-(b ^ 2 / (2 * e ^ 2 * h))) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (by intro _ _ _; positivity)
    _ = _ := by simp; ring

end
end MindFormal.AstraCarried
