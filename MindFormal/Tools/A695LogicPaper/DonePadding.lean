import MindFormal.Tools.A695LogicPaper.ReturnAccounting

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.RandomInput
open A595Paper

theorem center_idempotent (s : Tape Symbol) : s.apply (.write 1 (s.view 1))=s := by
  apply tape_ext
  · simp [Tape.apply,Tape.view,Function.update_eq_self]
  · rfl

theorem done_not_draw (c : Configuration State Cell) : (doneTape c).view≠drawView := by
  apply annotation_not_draw
  simp [doneTape,decorate,Tape.view]

theorem done_idempotent (c : Configuration State Cell) :
    (doneTape c).apply (table (doneTape c).view)=doneTape c := by
  have ht : table (doneTape c).view=.write 1 ((doneTape c).view 1) := by
    simp [table,localTable,doneTape,decorate,Tape.view]
  rw [ht]
  exact center_idempotent _

/-- Completion padding uses real ordinary commands. It is independent of
all future bits and retains every register written by the computation. -/
theorem done_run (c : Configuration State Cell) (n : ℕ) :
    OrdinaryRun (doneTape c) n (doneTape c) := by
  induction n with
  | zero => exact .nil _
  | succ n ih => exact .cons (done_not_draw c) (done_idempotent c) ih

theorem done_padding (u : ℕ → Bool) (offset n : ℕ) (c : Configuration State Cell) :
    execute u offset n (doneTape c)=doneTape c ∧ drawVisits u offset n (doneTape c)=0 :=
  ⟨execute_ordinary u offset (done_run c n),drawVisits_ordinary u offset (done_run c n)⟩

end MindFormal.A695LogicPaper.RandomInput
