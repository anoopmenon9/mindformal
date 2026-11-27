import MindFormal.Tools.ScalarExit.Tube
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
namespace MindFormal.ScalarExit
noncomputable section
open Set

/-- The upper exit of the sufficient asymmetric interval excludes a wrong
native answer. No independence or ordering of the two stopping times is
assumed. All path errors end at the actual answer. -/
theorem sufficient_upper_exit {a S L e t s : ℝ} (hL : L=2*a-S)
    (hLp : 0 < L) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (x y Z : ℝ → ℝ)
    (tube : ∀ u ∈ Icc (0:ℝ) t,
      |x u-(S+Z u)/2| ≤ e ∧ |y u-(S-Z u)/2| ≤ e)
    (beforeAnswer : ∀ u ∈ Ico (0:ℝ) t, x u<a ∧ y u<a)
    (beforeExit : ∀ u ∈ Ico (0:ℝ) s, -L+2*e < Z u)
    (hit : Z s=L+2*e) : y t ≠ a := by
  intro wrong
  rcases le_total t s with hts | hst
  · have hy := (abs_le.mp (tube t ⟨ht,le_rfl⟩).2).2
    rcases hts.lt_or_eq with hlt | heq
    · have hz := beforeExit t ⟨ht,hlt⟩
      linarith
    · rw [heq,hit] at hy
      rw [heq] at wrong
      linarith
  · rcases hst.lt_or_eq with hlt | heq
    · have hx := (abs_le.mp (tube s ⟨hs,hlt.le⟩).1).1
      have ha := (beforeAnswer s ⟨hs,hlt⟩).1
      rw [hit] at hx
      linarith
    · have hy := (abs_le.mp (tube t ⟨ht,le_rfl⟩).2).2
      rw [← heq,hit] at hy
      rw [← heq] at wrong
      linarith

/-- A correct native answer forces the upper exit of the necessary
asymmetric interval. Equality at a boundary is included explicitly. -/
theorem necessary_upper_exit {a S L e t s : ℝ} (hL : L=2*a-S)
    (hLp : 0 < L) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (x y Z : ℝ → ℝ)
    (tube : ∀ u ∈ Icc (0:ℝ) t,
      |x u-(S+Z u)/2| ≤ e ∧ |y u-(S-Z u)/2| ≤ e)
    (beforeAnswer : ∀ u ∈ Ico (0:ℝ) t, x u<a ∧ y u<a)
    (beforeExit : ∀ u ∈ Ico (0:ℝ) s, Z u<L-2*e)
    (hit : Z s= -L-2*e ∨ Z s=L-2*e) (correct : x t=a) : Z s=L-2*e := by
  rcases hit with lower | upper
  · exfalso
    rcases le_total t s with hts | hst
    · have hx := (abs_le.mp (tube t ⟨ht,le_rfl⟩).1).2
      rcases hts.lt_or_eq with hlt | heq
      · have hz := beforeExit t ⟨ht,hlt⟩
        linarith
      · rw [heq,lower] at hx
        rw [heq] at correct
        linarith
    · rcases hst.lt_or_eq with hlt | heq
      · have hy := (abs_le.mp (tube s ⟨hs,hlt.le⟩).2).1
        have ha := (beforeAnswer s ⟨hs,hlt⟩).2
        rw [lower] at hy
        linarith
      · have hx := (abs_le.mp (tube t ⟨ht,le_rfl⟩).1).2
        rw [← heq,lower] at hx
        rw [← heq] at correct
        linarith
  · exact upper

end
end MindFormal.ScalarExit
