import MindFormal.Chapters.Ch16.A695LogicPaper.PaperNativeExecution
import MindFormal.Tools.A695LogicPaper.DiagnosticCompletion

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.PaperGames
noncomputable section
open Set MeasureTheory A595Paper PrivatePaper RandomInput BooleanArithmetic
open IntegerProgram GenericPaper
open scoped NNReal

namespace Arithmetic
variable (A : Arithmetic)

theorem plain_compiled_read :
    readWords A.width A.compiled.placement.words (run A.compiled.code A.memory)=
      evaluate A.commands A.input := by
  have h:=A.compiled_read (fun _ ↦ false)
  have he : A.program.description.scannedMemory (fun _ ↦ false) 0 A.memory
      (fun _ ↦ false)=A.memory := by
    funext a
    simp [Description.scannedMemory]
  rw [he] at h
  exact h

theorem diagnostic_registers : 2<A.program.registers := by
  have h : 2<A.placement.fresh:=InputBank.one_bound A.width 0 0 A.registers
  have hf : A.placement.fresh≤A.compiled.placement.fresh := by
    change A.placement.fresh≤(compile A.width 1 2 A.commands A.placement).placement.fresh
    rw [compile_fresh]
    omega
  exact h.trans_le (hf.trans (le_max_right _ _))

/-- The first mark and all later computation belong to the same tape.
No memory is installed after the diagnostic. -/
theorem diagnostic_output (r : ℕ) (hr : r<A.program.registers)
    (u : ℕ → Bool) (j : ℕ) :
    readWords A.width A.compiled.placement.words
      (readMemory A.program.description (execute u 0 A.deadline
        (A.program.description.diagnosticTape A.memory r))) j=
      evaluate A.commands A.input j := by
  obtain ⟨bit,he⟩:=A.program.complete_diagnostic u 0 A.memory r hr A.compiled_positive
  change readWords A.width A.compiled.placement.words
    (readMemory A.program.description (execute u 0 (A.program.commandCap 0-1)
      (A.program.description.diagnosticTape A.memory r))) j=_
  rw [he]
  convert congrFun A.plain_compiled_read j using 1
  apply congrArg wordValue
  funext i
  exact completed_read A.program _ bit _ (A.compiled_words j i)

end Arithmetic

namespace Execution

def diagnostic (A : Arithmetic) (r : ℕ) (hr : r<A.program.registers) : Execution where
  arithmetic:=A
  initial:=A.program.description.diagnosticTape A.memory r
  count:=A.deadline
  output:=A.diagnostic_output r hr

end Execution

variable {Ω : Type*} [MeasurableSpace Ω]
  (P : EnvelopeParameters (viewCount Symbol)) (σs : ℝ) (hs : P.parameters.σ ≤ σs)
  (ground : EquationGround Ω (PageFamily.Coord (viewCount Symbol+4)))
  (complete : CompletedEquationGround ground)
  (v : Fin (viewCount Symbol+4) → PageFamily.Values)
  (A : Arithmetic) (r : ℕ) (hr : r<A.program.registers)

/-- The opponent's actual prepared V act emits its literal diagnostic.
Its decoded write is idempotent and leaves the same physical tape for all
later arithmetic and submission; the neural state is never reset. -/
theorem native_diagnostic_mark (ω : Ω) :
    let F:=Execution.diagnostic A r hr
    let E:=arithmeticExperiment P σs hs ground complete v F
    (((E.supportHistory ω).native F.count false).search 0).event=some (0,0) ∧
    drawDecode bitGlyph (.write 1 (F.initial.view 1)) RandomInput.table
      (0 : Fin (viewCount Symbol+4))=.write 1 (bitGlyph (A.memory r)) ∧
    receivedPaper E F.initial
      (drawDecode bitGlyph (.write 1 (F.initial.view 1)) RandomInput.table) ω 0=F.initial := by
  dsimp only
  have hm:=A.program.description.diagnostic_mark A.memory r hr
  refine ⟨draw_prepared_first_act P σs hs ground complete A.deadline v _
    drawView bitGlyph _ RandomInput.table ω,?_,?_⟩
  · rw [drawDecode_zero]
    exact congrArg (Command.write 1) hm.1
  · exact (draw_prepared_first_paper P σs hs ground complete A.deadline v
      (A.program.description.diagnosticTape A.memory r) drawView bitGlyph
      (.write 1 ((A.program.description.diagnosticTape A.memory r).view 1))
      RandomInput.table ω).trans (by rw [hm.1];exact hm.2)

end
end MindFormal.A695LogicPaper.PaperGames
