import MindFormal.Tools.A695LogicPaper.PaperPrograms
import MindFormal.Chapters.Ch16.A695LogicPaper.PaperGameEpisode
import MindFormal.Chapters.Ch16.A695LogicPaper.PaperDiagnosticExecution

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.PaperGames
noncomputable section
open A595Paper RandomInput BooleanArithmetic GenericPaper IntegerProgram
attribute [local instance] Classical.propDecidable Classical.decEq

def closeFocal (b : Bool) (i : Fin 3) : Execution :=
  Execution.ordinary (closenessArithmetic (if i=1 then 5 else 0) b)

def closeRegisters (i : Fin 3) (k : Fin 2) : ℕ :=
  if i=1 then if k=0 then numeratorReg 5 else denominatorReg 5
  else if i=0 then if k=0 then 82 else 1
  else if k=0 then 81 else 61

def closeWords (b : Bool) (i : Fin 3) (k : Fin 2) : ℕ :=
  if i=1 then if k=0 then 35*4^5 else 7^5
  else if i=0 then if k=0 then 20*b.toNat else 1
  else if k=0 then 80*b.toNat else 7

theorem close_words (b : Bool) (i : Fin 3) :
    idealWords (closeFocal b i) (closeRegisters i)=closeWords b i := by
  funext k
  fin_cases i <;> fin_cases k
  · change evaluate (closenessCommands 0) (forecastInput b) 82=20*b.toNat
    exact (closeness_diagnostic 0 b).2.2.1
  · change evaluate (closenessCommands 0) (forecastInput b) (denominatorReg 0)=1
    simpa using (closeness_retains 0 b 0 le_rfl).2
  · change evaluate (closenessCommands 5) (forecastInput b) (numeratorReg 5)=35*4^5
    exact (closeness_retains 5 b 5 le_rfl).1
  · change evaluate (closenessCommands 5) (forecastInput b) (denominatorReg 5)=7^5
    exact (closeness_retains 5 b 5 le_rfl).2
  · change evaluate (closenessCommands 0) (forecastInput b) 81=80*b.toNat
    exact (closeness_diagnostic 0 b).2.1
  · change evaluate (closenessCommands 0) (forecastInput b) 61=7
    exact (closeness_diagnostic 0 b).2.2.2.2

def simpleCentipede (b : Bool) : Arithmetic :=
  boundedArithmetic [⟨30,.add 0 0⟩] (by decide) (centipedeInput b) 9 6
    (centipedeArithmetic b).supported (by
      intro r
      have hb : b.toNat ≤ 1:=by cases b <;> decide
      unfold centipedeInput
      split_ifs <;> omega)

def centFocal (b : Bool) (i : Fin 3) : Execution :=
  Execution.ordinary (if i=0 then simpleCentipede b else centipedeArithmetic b)

def centRegisters (i : Fin 3) (k : Fin 2) : ℕ :=
  if i=0 then if k=0 then 1 else 0
  else if i=1 then if k=0 then 0 else 20
  else if k=0 then 17 else 18

def centWords (b : Bool) (i : Fin 3) (k : Fin 2) : ℕ :=
  if i=0 then if k=0 then 1 else 0
  else if i=1 then if k=0 then 0 else 1
  else if k=0 then 1 else if b then 0 else 1

theorem cent_words (b : Bool) (i : Fin 3) :
    idealWords (centFocal b i) (centRegisters i)=centWords b i := by
  funext k
  fin_cases i <;> fin_cases k
  · rfl
  · rfl
  · cases b <;> rfl
  · exact (centipede_commands_correct b).2.2.2.2.2.2.1
  · exact (centipede_commands_correct b).2.2.2.1
  · exact (centipede_commands_correct b).2.2.2.2.1

/-- Opponents emit their actual literal diagnostic as their initial native
mark and then execute their later arithmetic on the same unreset tape. -/
def opponentExecution (b : Bool) : Execution :=
  let A:=closenessArithmetic 0 b
  Execution.diagnostic A (if b then 2 else 1) (by
    split_ifs <;> have h:=A.diagnostic_registers <;> omega)

def opponentCloseRegisters (k : Fin 2) : ℕ := if k=0 then 82 else 1

def opponentCentRegisters (k : Fin 2) : ℕ := if k=0 then 1 else 9

theorem opponent_close_words (b : Bool) :
    idealWords (opponentExecution b) opponentCloseRegisters=
      fun k ↦ if k=0 then 20*b.toNat else 1 := by
  funext k
  fin_cases k
  · exact (closeness_diagnostic 0 b).2.2.1
  · change evaluate (closenessCommands 0) (forecastInput b) (denominatorReg 0)=1
    simpa using (closeness_retains 0 b 0 le_rfl).2

theorem opponent_cent_words (b : Bool) :
    idealWords (opponentExecution b) opponentCentRegisters=
      fun k ↦ if k=0 then 1 else b.toNat := by
  funext k
  fin_cases k <;> cases b <;> rfl

theorem opponent_diagnostic_bit (b : Bool) :
    (opponentExecution b).initial.view 1=bitGlyph b ∧
    (opponentExecution b).initial.apply (.write 1 (bitGlyph b))=
      (opponentExecution b).initial := by
  have h : (closenessArithmetic 0 b).memory (if b then 2 else 1)=b := by
    cases b
    · exact (closenessArithmetic 0 false).memory_zero
    · exact (closenessArithmetic 0 true).memory_one
  have hm:=(closenessArithmetic 0 b).program.description.diagnostic_mark
    (closenessArithmetic 0 b).memory (if b then 2 else 1) (by
      change (if b then 2 else 1)<(closenessArithmetic 0 b).program.registers
      split_ifs <;> have hh:=(closenessArithmetic 0 b).diagnostic_registers <;> omega)
  rw [h] at hm
  exact hm


def bankGlyph : Symbol := ({atom:=.bank},.ready .scan)

/-- Every focal program starts with the same native mark independently of
the game, computation depth or diagnostic bit. Only scanned input differs. -/
theorem arithmetic_initial_center (A : Arithmetic) : A.tape.view 1=bankGlyph := by
  change (A.program.description.inputCells A.memory (fun _ ↦ false) 3,
    Annotation.ready State.scan)=bankGlyph
  rw [A.program.description.unmarked_cells]
  rw [(A.program.description.data_bank _ 3).mpr rfl]
  rfl

/-- The diagnostic is a literal finite code for 0/20 or Take/Pass. Its
copy is input data; multiplying by 20 and choosing the reply are native
arithmetic operations, not services performed by the external world. -/
theorem prepared_diagnostic_data (b : Bool) :
    forecastInput b 9=b.toNat ∧ centipedeInput b 8=b.toNat ∧
    (opponentExecution b).initial.view 1=bitGlyph b :=
  ⟨rfl,rfl,(opponent_diagnostic_bit b).1⟩

end
end MindFormal.A695LogicPaper.PaperGames
