import MindFormal.Tools.A617PaperConsumers.BooleanPrograms
import MindTag

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers

/-- 25.2.16. P: supplied interpreted marks, finite two-atom valuations and
NOR instructions retaining their actual operand/intermediate register reads.
H: the declared conditional, minor and conclusion interpretation. C: the
four NOR programs have their printed meanings and counts; conditional-bit
evaluation differs from searching all valuations for a counterexample. MP
and MT have no counterexample, whereas the positive-consequent refusal
control has one at (1,1). The sufficient source counts are 47,55,51. A stream
routes stored returned bits; the pure program does not furnish a native gate
winner or an acquired interpretation. Those are separate construction and
interface obligations, not a verdict computed by the external world. -/
@[clause "25.2" 16]
theorem result_25_2_16_L622 :
    (∀ a b, executeProgram notProgram a b 2 = !a ∧
      executeProgram orProgram a b 3 = (a || b) ∧
      executeProgram andProgram a b 4 = (a && b) ∧
      executeProgram ifProgram a b 4 = (!a || b) ∧
      notProgram.length = 1 ∧ orProgram.length = 2 ∧ andProgram.length = 3 ∧ ifProgram.length = 3) ∧
    (∀ p q, counterexampleFlag (fun p _ ↦ p) (fun _ q ↦ q) p q = false) ∧
    (∀ p q, counterexampleFlag (fun _ q ↦ !q) (fun p _ ↦ !p) p q = false) ∧
    counterexampleFlag (fun _ q ↦ q) (fun p _ ↦ !p) true true = true ∧
    consequenceBit (fun p _ ↦ p) (fun _ q ↦ q) = true ∧
    consequenceBit (fun _ q ↦ !q) (fun p _ ↦ !p) = true ∧
    consequenceBit (fun _ q ↦ q) (fun p _ ↦ !p) = false ∧
    consequenceCost 4 0 = 47 ∧ consequenceCost 4 2 = 55 ∧ consequenceCost 4 1 = 51 :=
  ⟨boolean_programs, consequence_programs⟩

end MindFormal.A617PaperConsumers
