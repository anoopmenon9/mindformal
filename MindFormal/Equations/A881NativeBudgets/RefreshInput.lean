import MindFormal.Equations.Basic

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A881NativeBudgets
noncomputable section
open scoped BigOperators

/-- A positive refresh target pays the complete other-input pool. Every
content, including self, occurs in J; only the receiver is removed in S.
This coefficient identity does not assert that a run realizes the input. -/
theorem positive_target_iff_input {C : Type*} [Fintype C] [DecidableEq C]
    (σ g : ℝ) (J : C → ℝ) (i : C) {b : ℝ}
    (hσ : 0 < σ) (hg : 0 < g) (hg1 : g < 1)
    (hJ : ∀ j, 0 ≤ J j) (hb : 0 < b) :
    normalizedTarget σ g J i = b ↔
      b < 1 - g ∧ J i = (b + g) *
        (σ + ∑ j ∈ Finset.univ.erase i, J j) / (1 - b - g) := by
  let S := σ + ∑ j ∈ Finset.univ.erase i, J j
  have hP : pool σ J = S + J i := by
    dsimp only [pool, S]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    ring
  have hp := pool_pos σ J hσ hJ
  constructor
  · intro ht
    have hshare : J i / pool σ J - g = b := by
      by_cases hz : 0 ≤ J i / pool σ J - g
      · simpa only [normalizedTarget, max_eq_left hz] using ht
      · have : b = 0 := by
          simpa only [normalizedTarget, max_eq_right (le_of_not_ge hz)] using ht.symm
        linarith
    have hbelow : b < 1 - g := by
      rw [← ht]
      exact (normalizedTarget_bounds σ g J i hσ hg hg1 hJ).2
    refine ⟨hbelow, ?_⟩
    change J i = (b + g) * S / (1 - b - g)
    apply (eq_div_iff (by linarith : 1 - b - g ≠ 0)).2
    have hs : J i = (b + g) * (S + J i) := by
      rw [← hP]
      apply (div_eq_iff hp.ne').1
      linarith
    nlinarith
  · rintro ⟨hbelow, hi⟩
    have hs : J i * (1 - b - g) = (b + g) * S :=
      (eq_div_iff (by linarith : 1 - b - g ≠ 0)).1 hi
    have hshare : J i / pool σ J - g = b := by
      have hh : J i / pool σ J = b + g := by
        apply (div_eq_iff hp.ne').2
        rw [hP]
        nlinarith
      linarith
    simp only [normalizedTarget, hshare, max_eq_left hb.le]

end
end MindFormal.A881NativeBudgets
