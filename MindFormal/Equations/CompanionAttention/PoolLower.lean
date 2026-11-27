/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Equations.Basic

/-! A lower input and an upper bound on every other transformed load. -/

namespace MindFormal.CompanionAttention
noncomputable section
open scoped BigOperators

theorem full_pool_lower {C : Type*} [Fintype C] [DecidableEq C]
    (σ g : ℝ) (J : C → ℝ) (i : C) {Jlo Splus : ℝ}
    (hσ : 0 < σ) (hJ : ∀ j, 0 ≤ J j) (hlo : 0 < Jlo)
    (hi : Jlo ≤ J i) (hother : σ + ∑ j ∈ Finset.univ.erase i, J j ≤ Splus) :
    max (Jlo / (Jlo + Splus) - g) 0 ≤ normalizedTarget σ g J i := by
  have hS0 : 0 < σ + ∑ j ∈ Finset.univ.erase i, J j :=
    add_pos_of_pos_of_nonneg hσ (Finset.sum_nonneg fun j _ ↦ hJ j)
  have hS : 0 < Splus := hS0.trans_le hother
  have hp := pool_pos σ J hσ hJ
  have he : pool σ J = J i + (σ + ∑ j ∈ Finset.univ.erase i, J j) := by
    unfold pool
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    ring
  have hh : Jlo / (Jlo + Splus) ≤ J i / pool σ J := by
    rw [div_le_div_iff₀ (add_pos hlo hS) hp, he]
    have h₁ := mul_le_mul_of_nonneg_left hother hlo.le
    have h₂ := mul_le_mul_of_nonneg_right hi hS.le
    nlinarith
  exact max_le_max (sub_le_sub_right hh g) le_rfl

end
end MindFormal.CompanionAttention
