import MindFormal.Example.A617Choice.TrainingReadBudget
import MindFormal.Tools.A617Choice.TrainingBudgetLimit

set_option linter.style.header false

namespace MindFormal.A617Choice.TrainingFamily
noncomputable section
open Set Finset A617Judgment.Episodes
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {d : ℕ} (P : Parameters d)

def allRowPrice (t h : ℝ) : ℝ :=
  ∑ _ : PageFamily.Coord (d + 3), 2 * Real.exp (-(t ^ 2 / (2 * P.base.s ^ 2 * h)))

theorem trainingNoisePrice_le_all (t h : ℝ) :
    trainingNoisePrice P h t t t ≤ allRowPrice P t h := by
  let f := fun _ : PageFamily.Coord (d + 3) ↦
    2 * Real.exp (-(t ^ 2 / (2 * P.base.s ^ 2 * h)))
  calc
    _ = ∑ c ∈ Finset.univ.filter
        (fun c : PageFamily.Coord (d + 3) ↦ trainingLoading P c ≠ 0), f c := by
      unfold trainingNoisePrice
      apply Finset.sum_congr rfl
      intro c hc
      have hc' := (Finset.mem_filter.mp hc).2
      rcases c with c | (c | (c | c))
      all_goals simp only [trainingLoading, trainingAllowance] at hc' ⊢
      all_goals first | rfl | exact False.elim (hc' rfl)
    _ ≤ ∑ c, f c := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ ↦ by dsimp [f]; positivity)

theorem phaseNoisePrice_le_all (t : ℝ) (h : ℝ≥0) :
    phaseNoisePrice P h t t t ≤ allRowPrice P t h := by
  apply Finset.sum_le_sum
  intro c _
  by_cases hc : trainingLoading P c = 0
  · rw [StateExperiment.conditionalRowPrice, ite_eq_left hc]
    positivity
  · rw [StateExperiment.conditionalRowPrice, ite_eq_right hc]
    rcases c with c | (c | (c | c))
    all_goals simp only [trainingLoading, trainingAllowance] at hc ⊢
    all_goals first
    | exact False.elim (hc (by trivial))
    | exact le_of_eq (by congr 2; ring)

/-- A single strictly positive native loading pays all three complete row
unions. Shared original sources require no event independence. -/
theorem finite_read_noise_price {t T p : ℝ} (ht : 0 < t) (hT : 0 < T) (hp : 0 < p)
    (blank query : ℝ≥0) (hb : 0 < blank) (hq : 0 < query) :
    ∃ s : ℝ, 0 < s ∧ ∀ P : Parameters d, P.base.s = s →
      trainingNoisePrice P T t t t + phaseNoisePrice P blank t t t +
        phaseNoisePrice P query t t t < p := by
  let h : Fin 3 → ℝ := ![T, blank, query]
  have hh (i : Fin 3) : 0 < h i := by fin_cases i <;> assumption
  obtain ⟨s, hs, hsum⟩ := Training.Tuning.finite_noise_price
    (I := Fin 3 × PageFamily.Coord (d + 3)) (fun _ ↦ t) (fun i ↦ h i.1)
    (fun _ ↦ ht) (fun i ↦ hh i.1) hp
  refine ⟨s, hs, fun P hP ↦ ?_⟩
  have hall : allRowPrice P t T + allRowPrice P t blank + allRowPrice P t query < p := by
    simpa [Fintype.sum_prod_type, Fin.sum_univ_succ, h, allRowPrice, hP, add_assoc] using hsum
  exact (add_le_add (add_le_add (trainingNoisePrice_le_all P t T)
    (phaseNoisePrice_le_all P t blank)) (phaseNoisePrice_le_all P t query)).trans_lt hall

end
end MindFormal.A617Choice.TrainingFamily
