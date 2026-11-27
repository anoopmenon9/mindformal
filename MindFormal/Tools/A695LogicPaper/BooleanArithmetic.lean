import MindFormal.Tools.A630PaperPrograms.BooleanPrograms

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.BooleanArithmetic
open A630PaperPrograms

/-- Three input wires followed by seventeen literal NOR instructions.
The sum is wire 12 and carry wire 19. All intermediate wires remain in
the register bank and are executed, including the retained XOR stages. -/
def fullAdder : List Gate :=
  [(0,1),(0,3),(1,3),(4,5),(6,6),
   (7,2),(7,8),(2,8),(9,10),(11,11),
   (0,0),(1,1),(13,14),(2,2),(6,16),(15,17),(18,18)]

theorem fullAdder_topological : topological fullAdder 3=true := by decide

theorem fullAdder_count : fullAdder.length=17 ∧ fullAdder.length≤20 := by decide

theorem fullAdder_correct (a b c : Bool) :
    let result := execute fullAdder [a,b,c]
    result.getD 12 false=Bool.xor (Bool.xor a b) c ∧
      result.getD 19 false=((a && b) || (c && Bool.xor a b)) ∧
      (result.getD 12 false).toNat+2*(result.getD 19 false).toNat=
        a.toNat+b.toNat+c.toNat := by
  cases a <;> cases b <;> cases c <;> decide

end MindFormal.A695LogicPaper.BooleanArithmetic
