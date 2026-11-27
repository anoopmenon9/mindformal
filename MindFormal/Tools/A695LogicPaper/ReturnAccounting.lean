import MindFormal.Tools.A695LogicPaper.DrawAccounting

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.RandomInput
open A595Paper

theorem readonly_run (f : ℤ → Cell) (z : ℤ) (q q' : State) (right : Bool)
    (ho : (config f z q).pack.view≠drawView)
    (ht : transition q (f z)=some (q',f z,right)) :
    OrdinaryRun (config f z q).pack 5 (config f (z+direction right) q').pack := by
  simpa only [config,step_readonly] using readonly_ordinary (config f z q) q' right ho ht

theorem back_run (f : ℤ → Cell) (bank : ℤ) (n : ℕ)
    (hb : ∀ z,(f z).atom=.bank ↔ z=bank) :
    OrdinaryRun (config f (bank+n) .back).pack (5*n) (config f bank .back).pack := by
  induction n with
  | zero => simpa using OrdinaryRun.nil (config f bank .back).pack
  | succ n ih =>
    have hn : (f (bank+(n+1))).atom≠.bank := by
      intro he
      have hh := (hb _).mp he
      omega
    have ht : transition State.back (f (bank+(n+1)))=
        some (State.back,f (bank+(n+1)),false) := by simp only [transition,ite_eq_right hn]
    have hfirst := readonly_run f (bank+(n+1)) .back .back false (back_not_draw _ _) ht
    have he : (bank+(n+1))+direction false=bank+n := by simp [direction]; ring
    rw [he] at hfirst
    simpa only [Nat.cast_add,Nat.cast_one,Nat.mul_add,Nat.mul_one,Nat.add_comm]
      using hfirst.append ih

/-- No Draw is hidden in the return scan, bank turn, or entry command. -/
theorem return_run (f : ℤ → Cell) (n : ℕ)
    (hb : ∀ z,(f z).atom=.bank ↔ z=3) (hi : (f (4+n)).atom=.instruction) :
    OrdinaryRun (scanConfig f (4+n)).pack (5*n+15)
      (config f 3 (.compute .findInstruction)).pack := by
  have ho : (config f (4+n) .scan).pack.view≠drawView := instruction_not_draw f (4+n) hi
  have hfirst := readonly_run f (4+n) .scan .back false ho
    (by simp only [transition,hi,ite_true])
  have he : (4+(n : ℤ))+direction false=3+n := by simp [direction]; ring
  rw [he] at hfirst
  have hback := back_run f 3 n hb
  have hbank := readonly_run f 3 .back .turn true (back_not_draw _ _)
    (by simp only [transition,(hb 3).mpr rfl,ite_true])
  have hturn := readonly_run f 4 .turn (.compute .findInstruction) false
    (turn_not_draw _ _) rfl
  have hbpos : (3 : ℤ)+direction true=4 := rfl
  have htpos : (4 : ℤ)+direction false=3 := rfl
  rw [hbpos] at hbank
  rw [htpos] at hturn
  change OrdinaryRun (config f (4+n) .scan).pack (5*n+15) _
  have hh := hfirst.append (hback.append (hbank.append hturn))
  convert hh using 1
  omega

theorem drawVisits_return (u : ℕ → Bool) (offset : ℕ) (f : ℤ → Cell) (n : ℕ)
    (hb : ∀ z,(f z).atom=.bank ↔ z=3) (hi : (f (4+n)).atom=.instruction) :
    drawVisits u offset (5*n+15) (scanConfig f (4+n)).pack=0 :=
  drawVisits_ordinary u offset (return_run f n hb hi)

end MindFormal.A695LogicPaper.RandomInput
