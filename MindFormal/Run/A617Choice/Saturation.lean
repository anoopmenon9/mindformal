import MindFormal.Equations.Foundations
import Mathlib.Tactic

set_option linter.style.header false

namespace MindFormal.A617Choice
noncomputable section
open Finset
open scoped BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A selected raw load bounded below by M dominates the complete pool.
The error retains sigma and every other positive load; no support is omitted. -/
theorem saturated_target {σ g M B : ℝ} (hσ : 0 < σ) (hg : 0 < g) (hg1 : g < 1)
    (hM : 0 < M) (Z : I → ℝ) (hZ : ∀ i, 0 ≤ Z i) (e : I)
    (he : M ≤ Z e) (hother : σ + ∑ j ∈ univ.erase e, Z j ≤ B) (i : I) :
    |normalizedTarget σ g Z i - (if e = i then 1 - g else 0)| ≤ B / M := by
  let S := σ + ∑ j ∈ univ.erase e, Z j
  have hS : 0 < S := add_pos_of_pos_of_nonneg hσ (sum_nonneg fun j _ ↦ hZ j)
  have hSB : S ≤ B := hother
  have hP : 0 < pool σ Z := pool_pos σ Z hσ hZ
  have hsplit : pool σ Z = Z e + S := by
    have hh := sum_erase_add (s := univ) (f := Z) (mem_univ e)
    dsimp [pool, S]
    linarith
  have hMP : M ≤ pool σ Z := by rw [hsplit]; linarith
  have hfrac : S / pool σ Z ≤ B / M :=
    (div_le_div_of_nonneg_right hSB hP.le).trans
      (div_le_div_of_nonneg_left (hS.le.trans hSB) hM hMP)
  by_cases hi : e = i
  · subst i
    have hshare : Z e / pool σ Z ≤ 1 := (div_le_one hP).2 (by rw [hsplit]; linarith)
    have hT : normalizedTarget σ g Z e ≤ 1 - g := by
      exact max_le (by linarith) (by linarith)
    rw [ite_eq_left rfl, abs_of_nonpos (sub_nonpos.mpr hT)]
    have hl : Z e / pool σ Z - g ≤ normalizedTarget σ g Z e := le_max_left _ _
    have hid : 1 - Z e / pool σ Z = S / pool σ Z := by
      apply (eq_div_iff hP.ne').2
      field_simp
      linarith [hsplit]
    calc
      _ ≤ 1 - Z e / pool σ Z := by linarith
      _ = S / pool σ Z := hid
      _ ≤ _ := hfrac
  · have hi' : i ≠ e := Ne.symm hi
    have hmem : i ∈ univ.erase e := mem_erase.mpr ⟨hi', mem_univ i⟩
    have hZi : Z i ≤ S := by
      have hh := single_le_sum (fun j (_ : j ∈ univ.erase e) ↦ hZ j) hmem
      dsimp [S]
      linarith
    have hTi : normalizedTarget σ g Z i ≤ Z i / pool σ Z :=
      max_le (by linarith) (div_nonneg (hZ i) hP.le)
    rw [ite_eq_right hi, sub_zero, abs_of_nonneg (le_max_right _ _)]
    exact hTi.trans ((div_le_div_of_nonneg_right hZi hP.le).trans hfrac)

end
end MindFormal.A617Choice
