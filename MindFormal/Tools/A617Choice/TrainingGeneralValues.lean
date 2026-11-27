import MindFormal.Tools.A617Choice.TrainingTerminal

set_option linter.style.header false

namespace MindFormal.A617Choice.Training.GeneralTuning
noncomputable section
open Set A617Judgment A617Judgment.Episodes A617Judgment.SupportLearning
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {d : ℕ} [NeZero d]

/-- The computed value reference has the same maximum principle at every
positive saturated target, with the exact scale D / A. -/
theorem reference_value_bounds {A q D : ℝ} (hA : 0 < A) (hq : 0 ≤ q) (hD : 0 ≤ D)
    (ε : ℝ) (η : Fin 2 → ℝ) (hη : ∀ b, 0 ≤ η b) (t : ℝ)
    (reward : Fin 2 → Fin d → ℝ) (hr : ∀ b i, 0 ≤ reward b i ∧ reward b i ≤ D)
    {a : ℝ} (ha : 0 ≤ a) (i : Fin (d + 3)) (b : Fin 2) :
    0 ≤ (Tuning.parameters ε η t).reference reward (resetGenerator q hq)
      (fun _ ↦ 1 / (d : ℝ)) 1 A a (.inr (i, b)) ∧
    (Tuning.parameters ε η t).reference reward (resetGenerator q hq)
      (fun _ ↦ 1 / (d : ℝ)) 1 A a (.inr (i, b)) ≤ D / A := by
  by_cases hi : i.val < d
  · let j : Fin d := ⟨i.val, hi⟩
    have he : i = j.castAdd 3 := Fin.ext rfl
    rw [he, (Tuning.parameters ε η t).reference_value hq (by norm_num)
      (by norm_num [Tuning.parameters]) (by norm_num [Tuning.parameters]) hA]
    have hm : 0 ≤ (Tuning.parameters ε η t).η b / (Tuning.parameters ε η t).τ *
        A ^ 2 / (d : ℝ) := by
      change 0 ≤ (t ^ 4 * η b) / 1 * A ^ 2 / (d : ℝ)
      have hb := hη b
      positivity
    simpa only [Tuning.parameters, one_div_mul_eq_div] using
      valueReference_bounds (by norm_num : (0 : ℝ) ≤ 1) hA
        (unit_filter_bounds hq).1 (unit_filter_bounds hq).2 hm ha
        (reward b) (fun i ↦ (hr b i).1) (fun i ↦ (hr b i).2) j
  · rw [(Tuning.parameters ε η t).reference_value_extra reward _ _ 1 A a i hi b]
    exact ⟨le_rfl, div_nonneg hD hA.le⟩

/-- The unequal-dose inverse is unchanged by the training time dilation;
its rate normalization uses the prescribed saturated activity A. -/
theorem tuning_terminal {A q t : ℝ} (hA : 0 < A) (hq : 0 ≤ q) (ht : t ≠ 0)
    (ε x : ℝ) (reward : Fin 2 → Fin d → ℝ) (i : Fin d) (b : Fin 2) :
    let η := (d : ℝ) * x / A ^ 2
    let dose := if b = 0 then x else 2 * x
    (Tuning.parameters ε (fun b : Fin 2 ↦ if b = 0 then η else 2 * η) t).reference
      reward (resetGenerator q hq) (fun _ ↦ 1 / (d : ℝ)) 1 A (1 / t ^ 4)
      (.inr (i.castAdd 3, b)) =
      bank (meanFactor 1 A dose) (contrastFactor 1 A q dose) (reward b) i := by
  dsimp only
  rw [Block.reference_value _ hq (by norm_num) (by norm_num [Tuning.parameters])
    (by norm_num [Tuning.parameters]) hA]
  simp only [Tuning.parameters]
  rw [unit_filterC hq, unit_filterG hq, valueReference_bank]
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  congr 2
  all_goals split_ifs <;> field_simp [hd, hA.ne']

end
end MindFormal.A617Choice.Training.GeneralTuning
