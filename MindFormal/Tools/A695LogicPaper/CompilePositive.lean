import MindFormal.Tools.A695LogicPaper.IntegerSequence

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.IntegerProgram
open BooleanArithmetic

theorem emit_positive (b base zeroReg one : ℕ) (words : Words b) (op : Operation) :
    0<(emit b base zeroReg one words op).code.length := by
  cases op with
  | add x y => simpa only [emit,ripple_count] using (by omega : 0<17*(b+1))
  | mul x y =>
    simp only [emit,multiply_count,multiplyCost]
    omega
  | ge x y => simpa only [emit,compare_count] using (by omega : 0<18*(b+1))
  | select c x y => simpa only [emit,selectWords_count] using (by omega : 0<4*(b+1))

theorem compile_positive (b zeroReg one : ℕ) (cs : List Command) (p : Placement b)
    (hcs : 0<cs.length) : 0<(compile b zeroReg one cs p).code.length := by
  cases cs with
  | nil => simp at hcs
  | cons c cs =>
    have h := emit_positive b p.fresh zeroReg one p.words c.operation
    simp only [compile,List.length_append]
    omega

end MindFormal.A695LogicPaper.IntegerProgram
