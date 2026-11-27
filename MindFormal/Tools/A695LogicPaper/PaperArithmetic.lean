import MindFormal.Tools.A695LogicPaper.IntegerWidths
import MindFormal.Tools.A695LogicPaper.CompilePositive
import MindFormal.Tools.A695LogicPaper.ScannedInput
import MindFormal.Tools.A695LogicPaper.FixedDeadline
import MindFormal.Tools.A695LogicPaper.TapeWords

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.PaperGames
noncomputable section
open IntegerProgram BooleanArithmetic GenericPaper A595Paper RandomInput

/-- Only literal arithmetic syntax and prepared input integers occur here.
The input support and intermediate width conditions are encoding bounds. -/
structure Arithmetic where
  commands : List IntegerProgram.Command
  positive : 0<commands.length
  registers : ℕ
  input : Values
  supported : ∀ r,registers ≤ r → input r=0
  width : ℕ
  fits : Fits width commands input
  input_fits : ∀ r,input r<2^(width+1)

namespace Arithmetic
variable (A : Arithmetic)

def placement : Placement A.width :=
  ⟨InputBank.fresh A.width 0 0 A.registers,InputBank.words A.width 0 0 A.registers⟩

def memory : Memory := InputBank.memory A.width 0 0 A.registers A.input

def compiled : Compiled A.width :=
  compile A.width 1 2 A.commands A.placement

def program : Program := inputProgram A.compiled.code A.compiled.placement.fresh

def tape : Tape Symbol := A.program.initialRandomTape A.memory (fun _ ↦ false)

def deadline : ℕ := A.program.commandCap 0-1

theorem read_scanned (u : ℕ → Bool) :
    readWords A.width A.placement.words
      (A.program.description.scannedMemory u 0 A.memory (fun _ ↦ false))=A.input := by
  have hm : (fun _ : ℕ ↦ false)=InputBank.marked 0 0 := by
    funext a
    simp [InputBank.marked]
    omega
  rw [hm]
  have hh := InputBank.read_scanned A.width 0 0 A.registers A.program.description A.input u
    (by omega)
  change readWords A.width (InputBank.words A.width 0 0 A.registers)
    (A.program.description.scannedMemory u 0
      (InputBank.memory A.width 0 0 A.registers A.input) (InputBank.marked 0 0))=_
  rw [hh]
  funext r
  by_cases hr : r<A.registers
  · simp [InputBank.values,hr,Nat.mod_eq_of_lt (A.input_fits r)]
  · simp [InputBank.values,hr,A.supported r (by omega)]

theorem memory_zero : A.memory 1=false := InputBank.memory_zero A.width 0 0 A.registers A.input

theorem memory_one : A.memory 2=true := InputBank.memory_one A.width 0 0 A.registers A.input

theorem compiled_positive : 0<A.compiled.code.length :=
  compile_positive A.width 1 2 A.commands A.placement A.positive

theorem compiled_words : ∀ r i,A.compiled.placement.words r i<A.program.registers := by
  intro r i
  exact (compile_bound _ _ _ _ _ (InputBank.words_bound A.width 0 0 A.registers)
    (InputBank.zero_bound A.width 0 0 A.registers)
    (InputBank.one_bound A.width 0 0 A.registers) r i).trans_le
      (le_max_right _ _)

theorem compiled_read (u : ℕ → Bool) :
    readWords A.width A.compiled.placement.words
      (run A.compiled.code (A.program.description.scannedMemory u 0 A.memory (fun _ ↦ false)))=
        evaluate A.commands A.input := by
  let filled := A.program.description.scannedMemory u 0 A.memory (fun _ ↦ false)
  have he : filled=A.memory := by
    funext a
    simp [filled,Description.scannedMemory]
  have hh := compile_correct A.width 1 2 A.commands A.placement
    (InputBank.words_bound A.width 0 0 A.registers)
    (InputBank.zero_bound A.width 0 0 A.registers)
    (InputBank.one_bound A.width 0 0 A.registers) filled (by rw [he];exact A.memory_zero)
    (by rw [he];exact A.memory_one) (by rw [A.read_scanned u];exact A.fits)
  rw [A.read_scanned u] at hh
  exact hh

/-- No draw marks are present. The same physical interpreter scans all
input bits and executes every arithmetic gate, report and Done padding. -/
theorem physical_output (u : ℕ → Bool) (r : ℕ) :
    wordValue (fun i ↦ readMemory A.program.description
      (execute u 0 A.deadline A.tape) (A.compiled.placement.words r i))=
        evaluate A.commands A.input r := by
  obtain ⟨bit,_,he,_⟩ := A.program.complete_random_fixed u A.memory (fun _ ↦ false)
    rfl A.compiled_positive 0
  change wordValue (fun i ↦ readMemory A.program.description
    (execute u 0 (A.program.commandCap 0-1)
      (A.program.initialRandomTape A.memory (fun _ ↦ false)))
        (A.compiled.placement.words r i))=_
  rw [he]
  have hr := congrFun (A.compiled_read u) r
  convert hr using 1
  apply congrArg wordValue
  funext i
  exact completed_read A.program _ bit _ (A.compiled_words r i)

theorem physical_draws (u : ℕ → Bool) :
    ((Finset.range A.deadline).filter (fun k ↦
      (PrivatePaper.idealTape A.tape drawView bitGlyph
        (.write 1 (A.tape.view 1)) RandomInput.table u k).view=drawView)).card ≤ 0 := by
  simpa only [tape,deadline] using A.program.private_draw_cap u A.memory (fun _ ↦ false) 0
    rfl A.compiled_positive (by intro r hr;cases hr)

theorem gate_cap : A.compiled.code.length ≤ A.commands.length*(100*(A.width+1)^2) :=
  compile_cost _ _ _ _ _

end Arithmetic
end
end MindFormal.A695LogicPaper.PaperGames
