import MindFormal.Tools.A695LogicPaper.RandomScan

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.RandomInput
open A595Paper

def config (f : ℤ → Cell) (z : ℤ) (q : State) : Configuration State Cell := ⟨⟨f,z⟩,q⟩

theorem execute_readonly (u : ℕ → Bool) (offset : ℕ) (f : ℤ → Cell) (z : ℤ)
    (q q' : State) (right : Bool) (ho : (config f z q).pack.view≠drawView)
    (ht : transition q (f z)=some (q',f z,right)) :
    execute u offset 5 (config f z q).pack=
      (config f (z+direction right) q').pack := by
  have hh := execute_ordinary u offset (readonly_ordinary (config f z q) q' right ho ht)
  simpa only [config,step_readonly] using hh

theorem back_not_draw (f : ℤ → Cell) (z : ℤ) : (config f z .back).pack.view≠drawView := by
  apply annotation_not_draw
  simp [config,Configuration.pack,Tape.view]

theorem turn_not_draw (f : ℤ → Cell) (z : ℤ) : (config f z .turn).pack.view≠drawView := by
  apply annotation_not_draw
  simp [config,Configuration.pack,Tape.view]

theorem execute_back (u : ℕ → Bool) (offset : ℕ) (f : ℤ → Cell)
    (bank : ℤ) (n : ℕ) (hb : ∀ z,(f z).atom=.bank ↔ z=bank) :
    execute u offset (5*n) (config f (bank+n) .back).pack=(config f bank .back).pack := by
  induction n generalizing offset with
  | zero => simp only [execute,Nat.cast_zero,add_zero]
  | succ n ih =>
    have hn : (f (bank+(n+1))).atom≠.bank := by
      intro he
      have hh := (hb _).mp he
      omega
    have ht : transition State.back (f (bank+(n+1)))=
        some (State.back,f (bank+(n+1)),false) := by simp only [transition,ite_eq_right hn]
    have hh := execute_readonly u offset f (bank+(n+1)) .back .back false
      (back_not_draw _ _) ht
    have he : (bank+(n+1))+direction false=bank+n := by simp [direction]; ring
    rw [he] at hh
    simp only [Nat.cast_add,Nat.cast_one]
    rw [show 5*(n+1)=5+5*n by omega,execute_append,hh,ih]

theorem instruction_not_draw (f : ℤ → Cell) (z : ℤ) (hi : (f z).atom=.instruction) :
    (scanConfig f z).pack.view≠drawView := by
  intro he
  have hh := congrArg (fun v ↦ (v 1).1.atom) he
  simp [scanConfig,Configuration.pack,Tape.view,drawView,hi] at hh

/-- On reaching the first instruction, the interpreter scans back across
its own populated bank and enters the fixed NOR control. It neither resets
the paper nor receives a second input from the world. -/
theorem execute_return (u : ℕ → Bool) (offset : ℕ) (f : ℤ → Cell) (n : ℕ)
    (hb : ∀ z,(f z).atom=.bank ↔ z=3) (hi : (f (4+n)).atom=.instruction) :
    execute u offset (5*n+15) (scanConfig f (4+n)).pack=
      (config f 3 (.compute .findInstruction)).pack := by
  have hfirst := execute_readonly u offset f (4+n) .scan .back false
    (instruction_not_draw f (4+n) hi) (by simp only [transition,hi,ite_true])
  have hpos : (4+(n : ℤ))+direction false=3+n := by simp [direction]; ring
  rw [hpos] at hfirst
  have hback := execute_back u (offset+5) f 3 n hb
  have hbank := execute_readonly u (offset+5+5*n) f 3 .back .turn true
    (back_not_draw _ _) (by simp only [transition,(hb 3).mpr rfl,ite_true])
  have hturn := execute_readonly u (offset+5+5*n+5) f 4 .turn
    (.compute .findInstruction) false (turn_not_draw _ _) rfl
  have hbpos : (3 : ℤ)+direction true=4 := rfl
  have htpos : (4 : ℤ)+direction false=3 := rfl
  rw [hbpos] at hbank
  rw [htpos] at hturn
  change execute u offset (5*n+15) (config f (4+n) .scan).pack=_
  rw [show 5*n+15=5+(5*n+(5+5)) by omega,execute_append,hfirst]
  rw [execute_append,hback,execute_append,hbank,hturn]

end MindFormal.A695LogicPaper.RandomInput
