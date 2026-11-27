import MindFormal.Example.A617Choice.TrainingGeneralReadExistence
import MindFormal.Tools.A617Choice.TrainingGeneralRecipe
import MindFormal.Example.A617Choice.TrainingProfileRun
import MindFormal.Example.A617Choice.TrainingQueryPath

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Choice.TrainingFamily.General
noncomputable section
open Set Matrix A617Judgment.Episodes A617Judgment.SupportLearning
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {J : Type*} {d : ℕ} [NeZero d] {z b : J → Fin d → ℝ}

def recipeRate {A : ℝ} (R : Training.GeneralTuning.ProfileRecipe A z b) : ℝ :=
  d * R.x / A ^ 2

theorem recipeRate_pos {A : ℝ} (hA : 0 < A)
    (R : Training.GeneralTuning.ProfileRecipe A z b) : 0 < recipeRate R := by
  have hx := R.x_pos
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  unfold recipeRate
  positivity

def recipeParameters {A : ℝ} (hA : 0 < A) (hA1 : A < 1)
    (R : Training.GeneralTuning.ProfileRecipe A z b) (L σ s t : ℝ)
    (hL : 0 < L) (hσ : 0 < σ) (hs : 0 < s) (ht : 0 < t) (ht1 : t < 1) :=
  parameters (d := d) A R.ε L σ (recipeRate R) R.γ s t hA hA1 R.ε_pos hL hσ
    (recipeRate_pos hA R) R.γ_pos hs ht ht1

/-- One primitive preparation and numerical continuation plan for an entire
finite profile collection. The native history is constructed separately. -/
structure ChoicePlan (A : ℝ) (z b : J → Fin d → ℝ)
    (σstar Qu δ tol bmin p : ℝ) (query : ℝ≥0) where
  A_pos : 0 < A
  A_lt_one : A < 1
  recipe : Training.GeneralTuning.ProfileRecipe A z b
  L : ℝ
  σ : ℝ
  s : ℝ
  t : ℝ
  L_pos : 0 < L
  σ_pos : 0 < σ
  s_pos : 0 < s
  t_pos : 0 < t
  t_lt_one : t < 1
  blank : ℝ≥0
  blank_gt_one : 1 < (blank : ℝ)
  certificate : (j : J) → TrainingCertificate
    (recipeParameters A_pos A_lt_one recipe L σ s t L_pos σ_pos s_pos t_pos t_lt_one)
    (recipe.reward j) (Training.resetGenerator recipe.q recipe.q_pos.le)
    (fun _ ↦ 1 / (d : ℝ)) (1 / t ^ 4)
  read : (j : J) → ReadCertificate (certificate j)
  input_scale : ∀ j, (certificate j).U = 1 / t
  accuracy : ∀ j, (certificate j).error < δ
  blank_eq : ∀ j, (read j).data.blank = blank
  query_eq : ∀ j, (read j).data.query = query
  query_bound : ∀ j, (read j).data.Uq = σ / σstar * Qu
  read_error : ∀ j, (read j).data.deterministicError < tol
  eligibility : ∀ j,
    (read j).data.cleared ((blank : ℝ) - 1) + 2 * recipe.γ * (read j).data.Δv < bmin
  failure : ∀ j, (read j).data.failure recipe.q.toNNReal < p

theorem choice_plan_from_recipe [Finite J] {A σstar Qu δ tol bmin p : ℝ}
    (hA : 0 < A) (hA1 : A < 1) (hσstar : 0 < σstar) (hQu : 0 ≤ Qu)
    (hδ : 0 < δ) (htol : 0 < tol) (hbmin : 0 < bmin) (hp : 0 < p)
    (query : ℝ≥0) (hquery : 0 < query)
    (R : Training.GeneralTuning.ProfileRecipe A z b) :
    ∃ C : ChoicePlan A z b σstar Qu δ tol bmin p query, C.recipe = R := by
  obtain ⟨L, hL, σ, hσ, t, ht, ht1, s, hs, blank, hblank, C, S, hh⟩ :=
    finite_read_certificates hA hA1 R.ε_pos (recipeRate_pos hA R) R.γ_pos
      R.D_nonneg hσstar hQu hδ htol hbmin hp R.q_pos.le query hquery
      R.reward R.reward_bounds
  exact ⟨{
    A_pos := hA
    A_lt_one := hA1
    recipe := R
    L := L
    σ := σ
    s := s
    t := t
    L_pos := hL
    σ_pos := hσ
    s_pos := hs
    t_pos := ht
    t_lt_one := ht1
    blank := blank
    blank_gt_one := hblank
    certificate := C
    read := S
    input_scale := fun j ↦ (hh j).1
    accuracy := fun j ↦ (hh j).2.2.1
    blank_eq := fun j ↦ (hh j).2.2.2.1
    query_eq := fun j ↦ (hh j).2.2.2.2.1
    query_bound := fun j ↦ (hh j).2.2.2.2.2.1
    read_error := fun j ↦ (hh j).2.2.2.2.2.2.2.1
    eligibility := fun j ↦ (hh j).2.2.2.2.2.2.2.2.1
    failure := fun j ↦ (hh j).2.2.2.2.2.2.2.2.2 }, rfl⟩

theorem choice_plan_exists [Finite J] {A σstar Qu δ tol bmin p : ℝ}
    (hA : 0 < A) (hA1 : A < 1) (hσstar : 0 < σstar) (hQu : 0 ≤ Qu)
    (hδ : 0 < δ) (htol : 0 < tol) (hbmin : 0 < bmin) (hp : 0 < p)
    (query : ℝ≥0) (hquery : 0 < query)
    (z b : J → Fin d → ℝ) (hz : ∀ j i, 0 < z j i) (hb : ∀ j i, 0 < b j i) :
    Nonempty (ChoicePlan A z b σstar Qu δ tol bmin p query) := by
  obtain ⟨R⟩ := Training.GeneralTuning.profile_recipe_exists hA z b hz hb
  obtain ⟨C, _⟩ :=
    choice_plan_from_recipe hA hA1 hσstar hQu hδ htol hbmin hp query hquery R
  exact ⟨C⟩

namespace ChoicePlan
variable {A σstar Qu δ tol bmin p : ℝ} {query : ℝ≥0}
    (C : ChoicePlan A z b σstar Qu δ tol bmin p query)

def parameters : Parameters d :=
  recipeParameters C.A_pos C.A_lt_one C.recipe C.L C.σ C.s C.t
    C.L_pos C.σ_pos C.s_pos C.t_pos C.t_lt_one

def horizon : ℝ≥0 := ⟨1 / C.t ^ 4, by positivity⟩

theorem horizon_pos : 0 < C.horizon :=
  one_div_pos.mpr (pow_pos C.t_pos _)

theorem terminal_value (j : J) (i : Fin d) (k : Fin 2) :
    (C.certificate j).terminal (.inr (i.castAdd 3, k)) = C.recipe.target j k i := by
  unfold TrainingCertificate.terminal
  rw [C.input_scale j]
  unfold recipeParameters
  rw [scaled_block C.A_pos C.A_lt_one C.recipe.ε_pos C.L_pos C.σ_pos
    (recipeRate_pos C.A_pos C.recipe) C.recipe.γ_pos C.s_pos C.t_pos C.t_lt_one]
  norm_num only [parameters, General.parameters, scaledParameters, sub_sub_cancel]
  have hh := Training.GeneralTuning.tuning_terminal C.A_pos C.recipe.q_pos.le
    C.t_pos.ne' C.recipe.ε C.recipe.x (C.recipe.reward j) i k
  apply Eq.trans ?_ (C.recipe.inverse j k i)
  convert hh using 1
  simp [recipeRate]

theorem need (j : J) (i : Fin d) :
    (C.certificate j).need (i.castAdd 3) = b j i := by
  unfold TrainingCertificate.need
  rw [C.terminal_value j i 0, C.terminal_value j i 1]
  exact C.recipe.requirement j i

end ChoicePlan
end
end MindFormal.A617Choice.TrainingFamily.General
