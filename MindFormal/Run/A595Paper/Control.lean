import MindFormal.Run.A595Paper.History
import MindFormal.Tools.A595Paper.Ports

set_option linter.style.header false

/-! Deterministic meaning of a fixed local command table. This defines
the tape evolution from the initial paper; it does not assume that the
mind follows it. The native simulation theorem proves that separately. -/
namespace MindFormal.A595Paper
noncomputable section

variable {Γ : Type*} [Fintype Γ]

def controlledTape (initial : Tape Γ) (start : Command Γ) (table : View Γ → Command Γ) :
    ℕ → Tape Γ
  | 0 => initial.apply start
  | k + 1 => (controlledTape initial start table k).apply
      (table (controlledTape initial start table k).view)

def controlledLabel (initial : Tape Γ) (start : Command Γ) (table : View Γ → Command Γ) :
    ℕ → Fin (viewCount Γ + 4)
  | 0 => 0
  | k + 1 => viewPort (controlledTape initial start table k).view

theorem controlled_prefix (initial : Tape Γ) (start : Command Γ)
    (table : View Γ → Command Γ) (k : ℕ) :
    labelsState initial (portCommand start table)
      (fun j : Fin (k + 1) ↦ .inl (controlledLabel initial start table j.val)) =
      controlledTape initial start table k := by
  induction k with
  | zero => simp [labelsState, controlledLabel, controlledTape, receive]
  | succ k ih =>
    rw [labelsState_succ]
    change receive (portCommand start table)
      (labelsState initial (portCommand start table)
        (fun j : Fin (k + 1) ↦ .inl (controlledLabel initial start table j.val)))
      (.inl (controlledLabel initial start table (k + 1))) = _
    rw [ih]
    simp only [controlledLabel, receive, portCommand_viewPort, controlledTape]

end
end MindFormal.A595Paper
