import MindFormal.Example.A617Judgment.EpisodeVectorQueryMap
import MindFormal.Example.PageReductions.QueryCoefficient
set_option linter.style.header false
namespace MindFormal.A617Judgment.VectorQuery
noncomputable section
open Set PageReductions
open scoped BigOperators
variable {N : ℕ}
/-- Relation approximation enters the original full pool through all N² entries. -/
theorem coefficient_error (P : Flat.Parameters N) (hres : P.residue = 0)
    (z : MindState (Fin N) 1 Unit Unit) (G : Fin N → Fin N → ℝ) (u : Fin N → ℝ)
    {X D : ℝ} (hz : PhysicalMindState z) (hx : ∀ i, mindActivity z i ≤ X)
    (hW : ∀ i j, |mindRelation z i j - G i j| ≤ D) (i : Fin N) :
    |normalizedTarget P.activity.σ P.activity.g
      (assembledInputs (canonicalPresenceData (Flat.mind P).drift)
        u 0 z) i-
      field P.activity.σ P.activity.g G u (mindActivity z) i| ≤
        (N+1)*N*X*D/P.activity.σ := by
  let A := assembledInputs (canonicalPresenceData (Flat.mind P).drift)
    u 0 z
  let B := raw G u (mindActivity z)
  have hX : 0 ≤ X := (hz.1 i).trans (hx i)
  have hD : 0 ≤ D := (abs_nonneg _).trans (hW i i)
  have hp (j : Fin N) : |A j-B j| ≤ N*X*D := by
    apply (abs_max_sub_max_le_abs _ _ 0).trans
    change |u j+P.focus*0+
      P.residue*mindTrace z j ()+(∑ k, mindRelation z j k*mindActivity z k)-
      (u j+∑ k, G j k*mindActivity z k)| ≤ _
    simp only [hres, mul_zero, zero_mul, add_zero, add_sub_add_left_eq_sub]
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ k, |mindRelation z j k*mindActivity z k-G j k*mindActivity z k| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin N, D*X := Finset.sum_le_sum fun k _ ↦ by
        rw [← sub_mul, abs_mul, abs_of_nonneg (hz.1 k)]
        exact mul_le_mul (hW j k) (hx k) (hz.1 k) hD
      _ = _ := by simp; ring
  have he := normalizedTarget_lipschitz (g := P.activity.g) P.activity.σ_pos A B
    (fun _ ↦ le_max_right _ _) (fun _ ↦ le_max_right _ _) i
  have hs : (∑ j, |A j-B j|) ≤ N*(N*X*D) := by
    simpa using Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) ↦ hp j)
  have hσ := P.activity.σ_pos
  apply he.trans ((mul_le_mul_of_nonneg_left hs (by positivity)).trans ?_)
  calc
    _ = (N/P.activity.σ)*(N*X*D) := by ring
    _ ≤ ((N+1)/P.activity.σ)*(N*X*D) := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by linarith) hσ.le) (by positivity)
    _ = _ := by ring


end
end MindFormal.A617Judgment.VectorQuery
