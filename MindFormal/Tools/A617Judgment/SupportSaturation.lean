import MindFormal.Tools.Corridor
import Mathlib
set_option linter.style.header false

namespace MindFormal.A617Judgment.SupportLearning
noncomputable section
open Set
open scoped BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- S16's finite-drive price, including all unselected load. The comparison
is the labelled saturated target, not a replacement for native normalization. -/
theorem saturation_error {σ g D E : ℝ} (hσ : 0 < σ) (hg : 0 ≤ g) (hg1 : g ≤ 1)
    (hD : 0 < D) (hE : 0 ≤ E) (u : I → ℝ) (hu : 0 ≤ u) (e : I)
    (he : D ≤ u e) (hother : ∑ j ∈ Finset.univ.erase e, u j ≤ E) (i : I) :
    |max (u i/(σ+∑ j,u j)-g) 0-(if i=e then 1-g else 0)| ≤ (σ+E)/D := by
  let P := σ+∑ j,u j
  have hP : 0 < P := add_pos_of_pos_of_nonneg hσ (Finset.sum_nonneg fun j _ ↦ hu j)
  have hPe : D ≤ P := by
    have hs := Finset.sum_erase_add (s := Finset.univ) u (Finset.mem_univ e)
    have ho : 0 ≤ ∑ j ∈ Finset.univ.erase e,u j := Finset.sum_nonneg fun j _ ↦ hu j
    dsimp only [P]
    linarith
  have hsum : P-u e ≤ σ+E := by
    dsimp only [P]
    linarith [Finset.sum_erase_add (s := Finset.univ) u (Finset.mem_univ e)]
  have hEi : 0 ≤ σ+E := by linarith
  have hratio : (P-u e)/P ≤ (σ+E)/D :=
    (div_le_div_of_nonneg_right hsum hP.le).trans (div_le_div_of_nonneg_left hEi hD hPe)
  have hsingle : u e ≤ ∑ j,u j :=
    Finset.single_le_sum (fun j _ ↦ hu j) (Finset.mem_univ e)
  have hse : u e/P ≤ 1 := (div_le_one hP).mpr (by dsimp only [P]; linarith)
  by_cases hie : i=e
  · subst i
    rw [ite_eq_left rfl]
    have htlo : 0 ≤ max (u e/P-g) 0 := le_max_right _ _
    have hthi : max (u e/P-g) 0 ≤ 1-g := max_le (by linarith) (by linarith)
    have ht : (1-g)-max (u e/P-g) 0 ≤ (P-u e)/P := by
      have hs : (P-u e)/P=1-u e/P := by field_simp
      rw [hs]
      linarith [le_max_left (u e/P-g) 0]
    change |max (u e/P-g) 0-(1-g)| ≤ _
    rw [abs_of_nonpos (by linarith)]
    linarith
  · rw [ite_eq_right hie,sub_zero]
    have himem : i ∈ Finset.univ.erase e := by simp [hie]
    have hie' : u i ≤ ∑ j ∈ Finset.univ.erase e,u j :=
      Finset.single_le_sum (fun j _ ↦ hu j) himem
    have hiP : u i ≤ P-u e := by
      dsimp only [P]
      linarith [Finset.sum_erase_add (s := Finset.univ) u (Finset.mem_univ e)]
    have hmax : max (u i/P-g) 0 ≤ u i/P :=
      max_le (by linarith) (div_nonneg (hu i) hP.le)
    change |max (u i/P-g) 0| ≤ _
    rw [abs_of_nonneg (le_max_right _ _)]
    exact hmax.trans ((div_le_div_of_nonneg_right hiP hP.le).trans hratio)

end
end MindFormal.A617Judgment.SupportLearning
