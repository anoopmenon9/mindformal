import MindFormal.Tools.A617Choice.TrainingComputedBounds

set_option linter.style.header false

namespace MindFormal.A617Choice.Training.Tuning
noncomputable section
open Set A617Judgment A617Judgment.Episodes A617Judgment.SupportLearning
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {d : ℕ} [NeZero d]

/-- Every value coordinate of the computed unit-filter reference stays
between zero and twice the largest delivered outcome, including the
primary and background coordinates. -/
theorem reference_value_bounds {q D : ℝ} (hq : 0 ≤ q) (hD : 0 ≤ D)
    (ε : ℝ) (η : Fin 2 → ℝ) (hη : ∀ b, 0 ≤ η b) (t : ℝ)
    (reward : Fin 2 → Fin d → ℝ) (hr : ∀ b i, 0 ≤ reward b i ∧ reward b i ≤ D)
    {a : ℝ} (ha : 0 ≤ a) (i : Fin (d + 3)) (b : Fin 2) :
    0 ≤ (parameters ε η t).reference reward (resetGenerator q hq)
      (fun _ ↦ 1 / (d : ℝ)) 1 (1 / 2) a (.inr (i, b)) ∧
    (parameters ε η t).reference reward (resetGenerator q hq)
      (fun _ ↦ 1 / (d : ℝ)) 1 (1 / 2) a (.inr (i, b)) ≤ 2 * D := by
  by_cases hi : i.val < d
  · let j : Fin d := ⟨i.val, hi⟩
    have he : i = j.castAdd 3 := Fin.ext rfl
    rw [he, (parameters ε η t).reference_value hq (by norm_num)
      (by norm_num [parameters]) (by norm_num [parameters]) (by norm_num)]
    have hm : 0 ≤ (parameters ε η t).η b / (parameters ε η t).τ * (1 / 2) ^ 2 / (d : ℝ) := by
      change 0 ≤ (t ^ 4 * η b) / 1 * (1 / 2) ^ 2 / (d : ℝ)
      have hb := hη b
      positivity
    simpa only [parameters, show (1 : ℝ) / (1 / 2) = 2 by norm_num] using
      valueReference_bounds (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) < 1 / 2)
        (unit_filter_bounds hq).1 (unit_filter_bounds hq).2 hm ha
        (reward b) (fun i ↦ (hr b i).1) (fun i ↦ (hr b i).2) j
  · rw [(parameters ε η t).reference_value_extra reward _ _ 1 (1 / 2) a i hi b]
    exact ⟨le_rfl, by positivity⟩

end
end MindFormal.A617Choice.Training.Tuning
