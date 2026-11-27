import MindFormal.Tools.A695LogicPaper.RandomInput

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.RandomInput
open A595Paper

def next (b : Bool) (s : Tape Symbol) : Tape Symbol :=
  if s.view=drawView then s.apply (.write 1 (bitGlyph b)) else s.apply (table s.view)

def execute (u : ℕ → Bool) : ℕ → ℕ → Tape Symbol → Tape Symbol
  | _,0,s => s
  | offset,n+1,s => execute u (offset+1) n (next (u offset) s)

theorem execute_append (u : ℕ → Bool) (offset n m : ℕ) (s : Tape Symbol) :
    execute u offset (n+m) s=execute u (offset+n) m (execute u offset n s) := by
  induction n generalizing offset s with
  | zero => simp only [Nat.zero_add,Nat.add_zero,execute]
  | succ n ih =>
    simp only [Nat.succ_add,execute,ih]
    congr 1

theorem execute_ordinary (u : ℕ → Bool) (offset : ℕ) {n : ℕ} {s t : Tape Symbol}
    (h : OrdinaryRun s n t) : execute u offset n s=t := by
  induction h generalizing offset with
  | nil => rfl
  | cons ho he tail ih =>
    simp only [execute,next,ite_eq_right ho,he]
    exact ih _

/-- The bit used at a marked input is precisely the current native Draw
innovation, not an integer supplied in the initial tape. -/
theorem execute_draw (u : ℕ → Bool) (offset : ℕ) (c : Configuration State Cell)
    (hq : c.control=.scan) (hd : c.pack.view=drawView) :
    execute u offset 1 c.pack=(fill c (u offset)).pack := by
  simp only [execute,next,hd,ite_true]
  exact literal_bit_write c hq _

theorem step_readonly (f : ℤ → Cell) (z : ℤ) (q q' : State) (right : Bool) :
    (Configuration.mk (Tape.mk f z) q).step q' (f z) right=
      Configuration.mk (Tape.mk f (z+direction right)) q' := by
  simp only [Configuration.step,Function.update_eq_self]

/-- Five ordinary native commands implement one scan move. -/
theorem execute_scan (u : ℕ → Bool) (offset : ℕ) (f : ℤ → Cell) (z : ℤ)
    (hi : (f z).atom≠.instruction)
    (ho : (Configuration.mk (Tape.mk f z) State.scan).pack.view≠drawView) :
    execute u offset 5 (Configuration.mk (Tape.mk f z) State.scan).pack=
      (Configuration.mk (Tape.mk f (z+1)) State.scan).pack := by
  have ht : transition State.scan (f z)=some (State.scan,f z,true) := by
    simp only [transition,ite_eq_right hi]
  have hh := execute_ordinary u offset
    (readonly_ordinary ⟨⟨f,z⟩,.scan⟩ .scan true ho ht)
  simpa [step_readonly,direction] using hh

end MindFormal.A695LogicPaper.RandomInput
