import MindFormal.Run.A595Paper.Control
import MindFormal.Tools.A595Paper.ControlCompiler

set_option linter.style.header false

namespace MindFormal.A595Paper
noncomputable section

theorem localIterate_succ_last {Γ : Type*} (table : View Γ → Command Γ)
    (n : ℕ) (s : Tape Γ) :
    localIterate table (n + 1) s =
      (localIterate table n s).apply (table (localIterate table n s).view) := by
  rw [localIterate_add table n 1]
  rfl

theorem controlledTape_iterate {Γ : Type*}
    (initial : Tape Γ) (start : Command Γ) (table : View Γ → Command Γ) (n : ℕ) :
    controlledTape initial start table n = localIterate table n (initial.apply start) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [controlledTape, ih, localIterate_succ_last]

theorem controlledTape_of_run {Γ : Type*}
    (initial : Tape Γ) (start : Command Γ) (table : View Γ → Command Γ)
    {n : ℕ} {final : Tape Γ} (h : LocalRun table (initial.apply start) n final) :
    controlledTape initial start table n = final := by
  rw [controlledTape_iterate]
  exact h.iterate

end
end MindFormal.A595Paper
