import MindFormal.Example.A617Choice.TrainingChoiceMenu

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Choice.TrainingFamily.General.ChoicePlan
noncomputable section
open Set A617Judgment A617Judgment.SupportLearning
open scoped NNReal
variable {J : Type*} {d : ℕ} [NeZero d] {z b : J → Fin d → ℝ}
  {A σstar Qu δ tol bmin p : ℝ} {query : ℝ≥0}
  (C : ChoicePlan A z b σstar Qu δ tol bmin p query)

def Acquired (j : J) (G : PhysicalGlobalData (d + 3) 2 Unit Unit) : Prop :=
  ∀ i : Fin d,
    |drive C.parameters.ε₀ C.parameters.L C.parameters.εF 1 0
        (mindValue (G.state C.horizon) (i.castAdd 3)) - z j i| ≤ (C.certificate j).error ∧
    |1 - C.parameters.γ * mindValue (G.state C.horizon) (i.castAdd 3) 0 () +
        C.parameters.γ * mindValue (G.state C.horizon) (i.castAdd 3) 1 () - b j i| ≤
      2 * C.recipe.γ * (C.certificate j).error

theorem acquired_of_error (j : J) (G : PhysicalGlobalData (d + 3) 2 Unit Unit)
    (he : ∀ c, |slowState (G.state C.horizon) c - (C.certificate j).terminal c| ≤
      (C.certificate j).error) : C.Acquired j G := by
  intro i
  have hp := he (.inr (i.castAdd 3, 0))
  have hm := he (.inr (i.castAdd 3, 1))
  rw [C.terminal_value j i 0] at hp
  rw [C.terminal_value j i 1] at hm
  change |mindValue (G.state C.horizon) (i.castAdd 3) 0 () - C.recipe.target j 0 i| ≤ _ at hp
  change |mindValue (G.state C.horizon) (i.castAdd 3) 1 () - C.recipe.target j 1 i| ≤ _ at hm
  have hr := (C.certificate j).affine_branch C.horizon
    ⟨C.horizon.coe_nonneg, le_rfl⟩ (i.castAdd 3)
  change 0 ≤ (C.certificate j).terminal (.inr (i.castAdd 3, 0)) ∧
    (C.certificate j).terminal (.inr (i.castAdd 3, 0)) ≤ C.parameters.L at hr
  rw [C.terminal_value j i 0] at hr
  constructor
  · calc
      _ = |min |mindValue (G.state C.horizon) (i.castAdd 3) 0 ()| C.parameters.L -
        C.recipe.target j 0 i| := by
          rw [ ← C.recipe.support j i]
          change |drive C.recipe.ε C.parameters.L C.parameters.εF 1 0 _ - _| = _
          unfold drive
          congr 1
          ring
      _ ≤ _ := (clip_distance_to_affine hr.1 hr.2).trans hp
  · have hid : 1 - C.parameters.γ * mindValue (G.state C.horizon) (i.castAdd 3) 0 () +
        C.parameters.γ * mindValue (G.state C.horizon) (i.castAdd 3) 1 () - b j i =
      -C.recipe.γ * (mindValue (G.state C.horizon) (i.castAdd 3) 0 () - C.recipe.target j 0 i) +
        C.recipe.γ * (mindValue (G.state C.horizon) (i.castAdd 3) 1 () -
          C.recipe.target j 1 i) := by
      rw [ ← C.recipe.requirement j i]
      change 1 - C.recipe.γ * _ + C.recipe.γ * _ - _ = _
      ring
    rw [hid]
    apply (abs_add_le _ _).trans
    simp only [abs_mul, abs_neg, abs_of_pos C.recipe.γ_pos]
    have hh0 := mul_le_mul_of_nonneg_left hp C.recipe.γ_pos.le
    have hh1 := mul_le_mul_of_nonneg_left hm C.recipe.γ_pos.le
    linarith

end
end MindFormal.A617Choice.TrainingFamily.General.ChoicePlan
