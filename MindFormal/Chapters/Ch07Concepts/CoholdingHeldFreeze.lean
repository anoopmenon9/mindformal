import MindFormal.Chapters.Ch07Concepts.CoholdingBoxBounds
import MindFormal.Chapters.Ch07Concepts.RowSolutions
import MindFormal.Tools.BrownianAbsorption.RowBudget
set_option linter.style.header false

namespace MindFormal.ConceptPreparation
noncomputable section
open Set
open scoped BigOperators
open CoholdingExample

variable {N : ℕ}

/-- A comparison view used only inside the writer estimate. All actual
relations and signed values are retained; activity and presence alone are
replaced by the finite block's prescribed coholding vector. -/
def freezeState (s : CoholdingExample.State N) (a : Fin N → ℝ) : CoholdingExample.State N
  | .inl ij => s (.inl ij)
  | .inr (.inl i) => a i
  | .inr (.inr (.inl iba)) => s (.inr (.inr (.inl iba)))
  | .inr (.inr (.inr il)) => a il.1

theorem freezeState_box {s : CoholdingExample.State N} {a : Fin N → ℝ} {X K V : ℝ}
    (hs : InFormationBox X K V s) (ha : ∀ i, a i ∈ Icc 0 X) :
    InFormationBox X K V (freezeState s a) := by
  exact ⟨ha, ha, hs.2.2⟩

theorem freezeState_distance {s : CoholdingExample.State N} {a : Fin N → ℝ} {δ : ℝ}
    (hδ : 0 ≤ δ) (hx : ∀ i, |mindActivity s i - a i| ≤ δ)
    (hr : ∀ i, |mindTrace s i () - a i| ≤ δ) : ‖s - freezeState s a‖ ≤ δ := by
  apply (pi_norm_le_iff_of_nonneg hδ).mpr
  intro c
  rcases c with ij | (i | (iba | il))
  · simp [freezeState, Pi.sub_apply, hδ]
  · exact hx i
  · simp [freezeState, Pi.sub_apply, hδ]
  · rcases il with ⟨i, l⟩
    cases l
    exact hr i

/-- Full II at the held view, including the prediction sum, all
diagonals, both writers and every retained signed relation coordinate. -/
theorem freezeState_relation (P : Parameters) (e : ℝ) (U : Fin N → ℝ)
    (s : CoholdingExample.State N) (a : Fin N → ℝ) (i j : Fin N) :
    assembledDrift (coefficients N P e) U 0 (freezeState s a) (.inl (i, j)) =
      coholdLoss P.m (9 / 10) (a i) a (fun j ↦ mindRelation s i j) j +
        coholdSource P.m (9 / 10) (U i) (a i) a j := by
  rw [formation_relation, coholdLoss_apply]
  simp only [mindTrace, mindActivity, mindRelation, freezeState, coholdSource]
  rw [show (∑ l, s (.inl (i, l)) * a l) = ∑ l, a l * s (.inl (i, l)) from
    Finset.sum_congr rfl (fun l _ ↦ mul_comm _ _)]
  ring

/-- C3--C4: activity and D4 errors perturb the complete writer by a
Euclidean forcing bill. No bound on actual signed values is spent, since
the frozen view carries them exactly. -/
theorem held_row_forcing_error (P : Parameters) (e : ℝ) (U : Fin N → ℝ)
    {s : CoholdingExample.State N} {a : Fin N → ℝ} {Ub X K V δ : ℝ}
    (hX : 0 ≤ X) (hK : 0 ≤ K) (hδ : 0 ≤ δ) (hU : ∀ i, |U i| ≤ Ub)
    (hs : InFormationBox X K V s) (ha : ∀ i, a i ∈ Icc 0 X)
    (hx : ∀ i, |mindActivity s i - a i| ≤ δ)
    (hr : ∀ i, |mindTrace s i () - a i| ≤ δ) (i : Fin N) :
    ‖(WithLp.toLp 2 (fun j ↦
      assembledDrift (coefficients N P e) U 0 s (.inl (i, j)) -
        (coholdLoss P.m (9 / 10) (a i) a (fun j ↦ mindRelation s i j) j +
          coholdSource P.m (9 / 10) (U i) (a i) a j)) : EuclideanSpace ℝ (Fin N))‖ ≤
      Real.sqrt N * sourceLW N P Ub X K * δ := by
  have hUb : 0 ≤ Ub := (abs_nonneg (U i)).trans (hU i)
  have hm : 0 < (P.m : ℝ) := by exact_mod_cast P.m_pos
  have hL : 0 ≤ sourceLW N P Ub X K := by
    unfold sourceLW
    positivity
  have hdist := freezeState_distance hδ hx hr
  have he (j : Fin N) := formation_relation_difference P e U hX hK hU hs
    (freezeState_box hs ha) i j
  have h := BrownianAbsorption.euclidean_row_budget (mul_nonneg hL hδ)
    (fun j ↦ assembledDrift (coefficients N P e) U 0 s (.inl (i, j)) -
      (coholdLoss P.m (9 / 10) (a i) a (fun j ↦ mindRelation s i j) j +
        coholdSource P.m (9 / 10) (U i) (a i) a j)) (fun j ↦ by
      rw [← freezeState_relation P e U s a i j]
      exact (he j).trans (mul_le_mul_of_nonneg_left hdist hL))
  simpa only [mul_assoc] using h

end
end MindFormal.ConceptPreparation
