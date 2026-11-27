/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Equations.SupportRead

/-! One transformed-input change, with every other pool member retained. -/
namespace MindFormal.CompanionSearch
noncomputable section
open scoped BigOperators
variable {C : Type*} [Fintype C] [DecidableEq C]

theorem single_input_competitor (σ g : ℝ) (J : C → ℝ) (h : C) (d : ℝ)
    (hσ : 0 < σ) (hg : 0 ≤ g) (hJ : ∀ i, 0 ≤ J i) (hd : 0 ≤ d) (j : C) (hj : j ≠ h) :
    let J' := fun i ↦ J i + if i = h then d else 0
    normalizedTarget σ g J' j ≤ normalizedTarget σ g J j ∧
    (0 < normalizedTarget σ g J' j →
      normalizedTarget σ g J' j - normalizedTarget σ g J j =
        -d * J j / (pool σ J * (pool σ J + d))) ∧
    (0 < d → 0 < normalizedTarget σ g J' j →
      normalizedTarget σ g J' j < normalizedTarget σ g J j) := by
  intro J'
  have hp := pool_pos σ J hσ hJ
  have hp' : 0 < pool σ J + d := by linarith
  have he : pool σ J' = pool σ J + d := by
    simp [J', pool, Finset.sum_add_distrib]
    ring
  have hej : J' j = J j := by simp [J', hj]
  have hshare : J j / (pool σ J + d) ≤ J j / pool σ J :=
    div_le_div_of_nonneg_left (hJ j) hp (by linarith)
  have hmono : normalizedTarget σ g J' j ≤ normalizedTarget σ g J j := by
    unfold normalizedTarget
    rw [he, hej]
    exact max_le_max (by linarith) le_rfl
  have hactive (ha : 0 < normalizedTarget σ g J' j) :
      normalizedTarget σ g J' j = J j / (pool σ J + d) - g ∧
      normalizedTarget σ g J j = J j / pool σ J - g := by
    have ha' := ha.trans_le hmono
    constructor
    · unfold normalizedTarget at *
      rw [he, hej] at *
      exact max_eq_left ((lt_max_iff.mp ha).resolve_right (lt_irrefl 0)).le
    · unfold normalizedTarget at *
      exact max_eq_left ((lt_max_iff.mp ha').resolve_right (lt_irrefl 0)).le
  refine ⟨hmono, ?_, ?_⟩
  · intro ha
    rw [(hactive ha).1, (hactive ha).2]
    field_simp
    ring
  · intro hd' ha
    have hpos : 0 < J j := by
      by_contra hn
      have hz : J j = 0 := le_antisymm (le_of_not_gt hn) (hJ j)
      have ha0 := ha
      rw [(hactive ha).1, hz, zero_div] at ha0
      linarith
    rw [(hactive ha).1, (hactive ha).2]
    exact sub_lt_sub_right (div_lt_div_of_pos_left hpos hp (by linarith)) g

end
end MindFormal.CompanionSearch
