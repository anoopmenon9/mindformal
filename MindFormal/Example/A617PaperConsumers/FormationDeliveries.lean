import MindFormal.Example.A617PaperConsumers.FormationWorld

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Formation
noncomputable section
open Set
attribute [local instance] Classical.decEq Classical.propDecidable

theorem presented_only_letters (w : Word) (t : ℝ) (i : Fin 6)
    (hi : presented w t i) : i.val < 2 := by
  obtain ⟨j, rfl, _⟩ := hi
  exact (w.2 j).isLt

theorem received_primary (ε td : ℝ) (stage : Fin 3) (w : Word)
    (p : ℝ × FiniteActionHistory (Fin 6)) (b : Fin 2) :
    received ε td stage w p (port b) = if p.1 ≤ td then ε else 2 * ε := by
  have hn : ¬ presented w p.1 (port b) := by
    intro h
    have hh := presented_only_letters w p.1 _ h
    dsimp [port] at hh
    omega
  have hprep : preparation stage p.1 (port b) = 0 := by
    have h : ¬ (port b).val < 2 := by dsimp [port]; omega
    exact ite_eq_right h
  have hsel : port b = port 0 ∨ port b = port 1 := by fin_cases b <;> simp
  have hC : port b ≠ 2 := by
    intro h
    have hh := congrArg Fin.val h
    dsimp [port] at hh
    omega
  simp [received, hprep, wordInput, hn, hsel, hC]

theorem primary_bounds {ε : ℝ} (hε : 0 ≤ ε) (td : ℝ) (stage : Fin 3) (w : Word)
    (p : ℝ × FiniteActionHistory (Fin 6)) (b : Fin 2) :
    ε ≤ received ε td stage w p (port b) ∧
      received ε td stage w p (port b) ≤ 2 * ε := by
  rw [received_primary]
  split_ifs <;> constructor <;> linarith

end
end MindFormal.A617PaperConsumers.Formation
