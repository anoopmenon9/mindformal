import MindFormal.Example.A617Choice.TrainingFiniteCertificates
import MindFormal.Tools.A617Choice.TrainingProfileRecipe

set_option linter.style.header false

namespace MindFormal.A617Choice.TrainingFamily
noncomputable section
open Set Matrix A617Judgment A617Judgment.Episodes A617Judgment.SupportLearning
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {J : Type*} {d : ℕ} [NeZero d] {z b : J → Fin d → ℝ}

def recipeRate (R : Training.ProfileRecipe z b) : ℝ := 4 * d * R.x

theorem recipeRate_pos (R : Training.ProfileRecipe z b) : 0 < recipeRate R := by
  have hx := R.x_pos
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  unfold recipeRate
  positivity

def recipeParameters (R : Training.ProfileRecipe z b) (L σ s t : ℝ)
    (hL : 0 < L) (hσ : 0 < σ) (hs : 0 < s) (ht : 0 < t) (ht1 : t < 1) : Parameters d :=
  scaledParameters R.ε L σ (recipeRate R) R.γ s t R.ε_pos hL hσ
    (recipeRate_pos R) R.γ_pos hs ht ht1

/-- A finite preparation plan contains primitive delivered statistics,
positive mind parameters and computed numerical certificates. Native
histories and successful bank events are derived from these data. -/
structure ProfilePlan (z b : J → Fin d → ℝ) (δ p : ℝ) where
  recipe : Training.ProfileRecipe z b
  L : ℝ
  σ : ℝ
  s : ℝ
  t : ℝ
  L_pos : 0 < L
  σ_pos : 0 < σ
  s_pos : 0 < s
  t_pos : 0 < t
  t_lt_one : t < 1
  certificate : (j : J) → TrainingCertificate
    (recipeParameters recipe L σ s t L_pos σ_pos s_pos t_pos t_lt_one) (recipe.reward j)
    (Training.resetGenerator recipe.q recipe.q_pos.le) (fun _ ↦ 1 / (d : ℝ)) (1 / t ^ 4)
  input_scale : ∀ j, (certificate j).U = 1 / t
  accuracy : ∀ j, (certificate j).error < δ / (1 + 2 * recipe.γ)
  failure : ∀ j, (certificate j).price recipe.q.toNNReal < p

theorem profile_plan_exists [Finite J] (z b : J → Fin d → ℝ)
    (hz : ∀ j i, 0 < z j i) (hb : ∀ j i, 0 < b j i)
    {δ p : ℝ} (hδ : 0 < δ) (hp : 0 < p) : Nonempty (ProfilePlan z b δ p) := by
  obtain ⟨R⟩ := Training.profile_recipe_exists z b hz hb
  have hg := R.γ_pos
  have hδ' : 0 < δ / (1 + 2 * R.γ) := by positivity
  obtain ⟨L, hL, t, ht, ht1, s, hs, C, hC⟩ := finite_scaled_certificates R.ε_pos
    (by norm_num : (0 : ℝ) < 1) (recipeRate_pos R) R.γ_pos R.D_nonneg
    (by norm_num : (1 / 2 : ℝ) < 1) hδ' hp R.q_pos.le R.reward R.reward_bounds
  exact ⟨{
    recipe := R
    L := L
    σ := 1
    s := s
    t := t
    L_pos := hL
    σ_pos := by norm_num
    s_pos := hs
    t_pos := ht
    t_lt_one := ht1
    certificate := C
    input_scale := fun j ↦ (hC j).1
    accuracy := fun j ↦ (hC j).2.1
    failure := fun j ↦ (hC j).2.2 }⟩

namespace ProfilePlan
variable {δ p : ℝ} (A : ProfilePlan z b δ p)

def parameters : Parameters d :=
  recipeParameters A.recipe A.L A.σ A.s A.t A.L_pos A.σ_pos A.s_pos A.t_pos A.t_lt_one

def horizon : ℝ≥0 := ⟨1 / A.t ^ 4, by positivity⟩

theorem horizon_pos : 0 < A.horizon := by
  change 0 < (⟨1 / A.t ^ 4, by positivity⟩ : ℝ≥0)
  exact one_div_pos.mpr (pow_pos A.t_pos _)

theorem terminal_value (j : J) (i : Fin d) (k : Fin 2) :
    (block A.parameters (A.certificate j).U).reference (A.recipe.reward j)
      (Training.resetGenerator A.recipe.q A.recipe.q_pos.le) (fun _ ↦ 1 / (d : ℝ))
      A.parameters.base.activity.ν (1 - A.parameters.base.activity.g) A.horizon
      (.inr (i.castAdd 3, k)) = A.recipe.target j k i := by
  rw [A.input_scale j]
  change (block (recipeParameters A.recipe A.L A.σ A.s A.t A.L_pos A.σ_pos A.s_pos A.t_pos
    A.t_lt_one)
    (1 / A.t)).reference _ _ _ _ _ _ _ = _
  unfold recipeParameters
  rw [scaled_block A.recipe.ε_pos A.L_pos A.σ_pos (recipeRate_pos A.recipe)
    A.recipe.γ_pos A.s_pos A.t_pos A.t_lt_one]
  norm_num only [parameters, recipeParameters, scaledParameters]
  have hh := Training.tuning_terminal A.recipe.q_pos.le A.t_pos.ne' A.recipe.ε
    A.recipe.x (A.recipe.reward j) i k
  apply Eq.trans ?_ (A.recipe.inverse j k i)
  convert hh using 1
  simp [recipeRate, horizon, NNReal.toReal]

end ProfilePlan
end
end MindFormal.A617Choice.TrainingFamily
