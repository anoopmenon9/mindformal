import MindFormal.Example.A617Choice.TrainingChoicePlan

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Choice.TrainingFamily.General
noncomputable section
open Set Finset A617Judgment.Episodes
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {J : Type*} {d : ℕ} [NeZero d] {z b : J → Fin d → ℝ}

/-- Offered options receive the common scale; only the nonsensed-as-option
background coordinate receives the independently specified pool load. -/
def menuInput (σ σstar ε bg : ℝ) (offered : Fin d → Bool) : Fin (d + 3) → ℝ :=
  Fin.addCases (fun i ↦ if offered i then σ / σstar else 0)
    (fun i : Fin 3 ↦ if i = 2 then σ / σstar * bg / ε else 0)

def menuSupport (z : Fin d → ℝ) (bg : ℝ) (offered : Fin d → Bool) :
    Fin (d + 3) → ℝ :=
  Fin.addCases (fun i ↦ if offered i then z i else 0)
    (fun i : Fin 3 ↦ if i = 2 then bg else 0)

omit [NeZero d] in
theorem menuInput_primary (σ σstar ε bg : ℝ) (offered : Fin d → Bool) (k : Fin 2) :
    menuInput σ σstar ε bg offered (primaryPort d k) = 0 := by
  fin_cases k <;> simp [menuInput, primaryPort, Fin.addCases]

omit [NeZero d] in
theorem menuInput_bounds {σ σstar ε bg Qu : ℝ}
    (hσ : 0 < σ) (hσstar : 0 < σstar) (hε : 0 < ε) (hbg : 0 ≤ bg)
    (hQu : 1 ≤ Qu) (hbgQ : bg / ε ≤ Qu) (offered : Fin d → Bool) :
    ∀ i, 0 ≤ menuInput σ σstar ε bg offered i ∧
      menuInput σ σstar ε bg offered i ≤ σ / σstar * Qu := by
  have hR : 0 ≤ σ / σstar := (div_pos hσ hσstar).le
  have hU : 0 ≤ σ / σstar * Qu := mul_nonneg hR (by linarith)
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro j
    simp only [menuInput, Fin.addCases_left]
    split_ifs
    · exact ⟨hR, by simpa only [mul_one] using mul_le_mul_of_nonneg_left hQu hR⟩
    · exact ⟨le_rfl, hU⟩
  · intro j
    simp only [menuInput, Fin.addCases_right]
    split_ifs
    · rw [mul_div_assoc]
      exact ⟨mul_nonneg hR (div_nonneg hbg hε.le),
        mul_le_mul_of_nonneg_left hbgQ hR⟩
    · exact ⟨le_rfl, hU⟩

omit [NeZero d] in
theorem menuSupport_sum (z : Fin d → ℝ) (bg : ℝ) (offered : Fin d → Bool) :
    ∑ i, menuSupport z bg offered i = (∑ i, if offered i then z i else 0) + bg := by
  rw [Fin.sum_univ_add]
  simp [menuSupport]

namespace ChoicePlan
variable {A σstar Qu δ tol bmin p : ℝ} {query : ℝ≥0}
    (C : ChoicePlan A z b σstar Qu δ tol bmin p query)

theorem terminal_extra (j : J) (i : Fin (d + 3)) (hi : ¬i.val < d) (k : Fin 2) :
    (C.certificate j).terminal (.inr (i, k)) = 0 :=
  Training.Block.reference_value_extra _ _ _ _ _ _ _ i hi k

theorem menu_support (j : J) (bg : ℝ) (offered : Fin d → Bool) (i : Fin (d + 3)) :
    menuInput C.σ σstar C.recipe.ε bg offered i *
        (C.parameters.ε₀ + (C.certificate j).terminal (.inr (i, 0))) =
      C.σ / σstar * menuSupport (z j) bg offered i := by
  refine Fin.addCases ?_ ?_ i
  · intro k
    simp only [menuInput, menuSupport, Fin.addCases_left]
    rw [C.terminal_value j k 0]
    change (if offered k then C.σ / σstar else 0) *
      (C.recipe.ε + C.recipe.target j 0 k) = _
    rw [C.recipe.support]
    split_ifs <;> ring
  · intro k
    rw [C.terminal_extra j (Fin.natAdd d k) (by simp only [Fin.val_natAdd]; omega) 0]
    simp only [menuInput, menuSupport, Fin.addCases_right, add_zero]
    change (if k = 2 then C.σ / σstar * bg / C.recipe.ε else 0) * C.recipe.ε = _
    split_ifs
    · field_simp [C.recipe.ε_pos.ne']
    · ring

/-- The complete computed reference has exactly the printed menu pool;
the actual nonzero primary/background banks are paid by continuation. -/
theorem menu_target (hσstar : 0 < σstar) (j : J) (bg : ℝ) (hbg : 0 ≤ bg)
    (offered : Fin d → Bool) (hz : ∀ i, 0 ≤ z j i) (i : Fin d) :
    (C.certificate j).target (menuInput C.σ σstar C.recipe.ε bg offered) (i.castAdd 3) =
      max ((if offered i then z j i else 0) /
        (σstar + (∑ k, if offered k then z j k else 0) + bg) - (1 - A)) 0 := by
  have hR : 0 < C.σ / σstar := div_pos C.σ_pos hσstar
  have hsum : 0 ≤ ∑ k, if offered k then z j k else 0 := by
    apply sum_nonneg
    intro k _
    split_ifs
    · exact hz k
    · exact le_rfl
  have hpool : 0 < σstar + (∑ k, if offered k then z j k else 0) + bg := by positivity
  unfold TrainingCertificate.target normalizedTarget pool
  have he : (fun k ↦ menuInput C.σ σstar C.recipe.ε bg offered k *
      (C.parameters.ε₀ + (C.certificate j).terminal (.inr (k, 0)))) =
      fun k ↦ C.σ / σstar * menuSupport (z j) bg offered k :=
    funext (C.menu_support j bg offered)
  change max ((menuInput C.σ σstar C.recipe.ε bg offered (i.castAdd 3) *
    (C.parameters.ε₀ + (C.certificate j).terminal (.inr (i.castAdd 3, 0)))) /
    (C.σ + ∑ k, menuInput C.σ σstar C.recipe.ε bg offered k *
      (C.parameters.ε₀ + (C.certificate j).terminal (.inr (k, 0)))) - (1 - A)) 0 = _
  rw [C.menu_support j bg offered (i.castAdd 3), he]
  rw [ ← mul_sum, menuSupport_sum]
  simp only [menuSupport, Fin.addCases_left]
  congr 2
  field_simp [C.σ_pos.ne', hσstar.ne', hpool.ne']
  ring

end ChoicePlan
end
end MindFormal.A617Choice.TrainingFamily.General
