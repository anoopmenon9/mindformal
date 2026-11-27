import MindFormal.Tools.A695LogicPaper.NativeCompletion

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.GenericPaper
open A595Paper RandomInput BooleanArithmetic

def readMemory (D : Description) (s : Tape Symbol) (r : ℕ) : Bool :=
  decide ((s.cells (D.slot r)).1.atom=.bit true)

theorem completed_read (P : Program) (memory : Memory) (bit : Bool)
    (r : ℕ) (hr : r<P.registers) :
    readMemory P.description (P.completedTape memory bit) r=memory r := by
  have hz : 4≤P.description.slot r := by
    change (4 : ℤ)≤P.description.reg r+r+1
    dsimp [Description.reg,Description.regNat]
    have h : (0 : ℤ)≤(P.description.registerStride : ℤ)*(r : ℤ) := by positivity
    omega
  have he : P.description.data (some ∘ memory) (P.description.slot r)=.bit (memory r) :=
    P.description.register_read _ r hr
  simp only [readMemory,Program.completedTape,doneTape,decorate,
    Configuration.mapControl,paperCells,reportData]
  simp only [Function.update_of_ne (show P.description.slot r≠0 by omega),
    Function.update_of_ne (show P.description.slot r≠1 by omega),
    Function.update_of_ne (show P.description.slot r≠2 by omega),he]
  cases memory r <;> rfl

end MindFormal.A695LogicPaper.GenericPaper
