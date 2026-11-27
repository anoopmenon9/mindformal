import MindFormal.Tools.A617Choice.TrainingValueBounds

set_option linter.style.header false

namespace MindFormal.A617Choice.Training
noncomputable section
open Set A617Judgment A617Judgment.Episodes A617Judgment.SupportLearning
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {d : ℕ} [NeZero d]

theorem unit_filterG {q : ℝ} (hq : 0 ≤ q) : filterG q 1 1 = uniformG q := by
  unfold filterG filterF uniformG
  field_simp
  ring

theorem unit_filterC {q : ℝ} (hq : 0 ≤ q) : filterF q 1 1 / filterG q 1 1 = uniformC q := by
  unfold filterG filterF uniformC
  field_simp
  ring

omit [NeZero d] in
theorem valueReference_bank (τ A q μ T : ℝ) (reward : Fin d → ℝ) (i : Fin d) :
    valueReference τ A (uniformC q) (uniformG q) μ reward T i =
      bank (meanFactor τ A (μ * T)) (contrastFactor τ A q (μ * T)) reward i := by
  unfold valueReference bank meanFactor contrastFactor
  rw [show - uniformG q * μ * T = -uniformG q * (μ * T) by ring]
  ring_nf

/-- Lengthening training with fixed unequal learning doses leaves the
two terminal reference banks exactly at the independently inverted doses. -/
theorem tuning_terminal {q t : ℝ} (hq : 0 ≤ q) (ht : t ≠ 0) (ε x : ℝ)
    (reward : Fin 2 → Fin d → ℝ) (i : Fin d) (b : Fin 2) :
    let η := (4 : ℝ) * d * x
    let dose := if b = 0 then x else 2 * x
    (Tuning.parameters ε (fun b : Fin 2 ↦ if b = 0 then η else 2 * η) t).reference
      reward (resetGenerator q hq) (fun _ ↦ 1 / (d : ℝ)) 1 (1 / 2) (1 / t ^ 4)
      (.inr (i.castAdd 3, b)) =
      bank (meanFactor 1 (1 / 2) dose) (contrastFactor 1 (1 / 2) q dose) (reward b) i := by
  dsimp only
  rw [Block.reference_value _ hq (by norm_num) (by norm_num [Tuning.parameters])
    (by norm_num [Tuning.parameters]) (by norm_num)]
  simp only [Tuning.parameters]
  rw [unit_filterC hq, unit_filterG hq, valueReference_bank]
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  congr 2
  all_goals
    split_ifs <;> field_simp [hd] <;> ring

end
end MindFormal.A617Choice.Training
