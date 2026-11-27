import MindFormal.Chapters.Ch16.A695LogicPaper.PaperWorkedPrograms
import MindFormal.Chapters.Ch16.A695LogicPaper.PaperReceiptExperiment

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.PaperGames
noncomputable section
open Set MeasureTheory A595Paper PrivatePaper RandomInput BooleanArithmetic
open scoped NNReal
attribute [local instance] Classical.propDecidable Classical.decEq

def readDiagnostic (s : Symbol) : Bool := decide (s=bitGlyph true)

theorem read_diagnostic_bit (b : Bool) : readDiagnostic (bitGlyph b)=b := by
  cases b <;> simp [readDiagnostic,bitGlyph]

variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
  [Countable Y] [MeasurableSingletonClass Y]
  (P : EnvelopeParameters (viewCount Symbol)) (σs : ℝ) (hs : P.parameters.σ ≤ σs)
  (ground : EquationGround Ω (PageFamily.Coord (viewCount Symbol+4)))
  (complete : CompletedEquationGround ground)
  (v : Fin (viewCount Symbol+4) → PageFamily.Values) (b : Bool)
  (Q : Receipt Symbol Ω Y ground.filtration)
local notation "E" => receiptExperiment P σs hs ground complete v
  (Execution.initial (opponentExecution b)) drawView bitGlyph
  (Command.write 1 (Tape.view (Execution.initial (opponentExecution b)) 1)) RandomInput.table Q
local notation "decode" => drawDecode bitGlyph
  (Command.write 1 (Tape.view (Execution.initial (opponentExecution b)) 1)) RandomInput.table

/-- The actual opponent mark is an ordinary native V write at zero. It
leaves the same tape in place for every later strategy instruction and final
submission. Both diagnostic meanings are literal finite data. -/
theorem receipt_diagnostic_record (ω : Ω) :
    ((((E).supportHistory ω).native Q.deadline false).search 0).event=some (0,0) ∧
    decode (0 : Fin (viewCount Symbol+4))=.write 1 (bitGlyph b) ∧
    receivedPaper (E) (opponentExecution b).initial decode ω 0=(opponentExecution b).initial := by
  have hz:=receipt_initial_ready P σs hs ground complete v
    (opponentExecution b).initial drawView bitGlyph
    (Command.write 1 ((opponentExecution b).initial.view 1)) RandomInput.table Q ω
  refine ⟨?_,?_,?_⟩
  · simpa only [receiptExperiment,drawExperiment,
      generalProgramReady,idealLabel,Nat.cast_zero] using hz.2.1
  · rw [drawDecode_zero,(opponent_diagnostic_bit b).1]
  · have hp:=hz.2.2
    change receivedPaper (E) (opponentExecution b).initial decode ω 0=
      (opponentExecution b).initial.apply
        (Command.write 1 ((opponentExecution b).initial.view 1)) at hp
    have hid : (opponentExecution b).initial.apply
        (Command.write 1 ((opponentExecution b).initial.view 1))=(opponentExecution b).initial := by
      rw [(opponent_diagnostic_bit b).1]
      exact (opponent_diagnostic_bit b).2
    exact hp.trans hid

/-- The prepared input bit is bound to that actual prior opponent record.
The focal interpreter scans/copies it and executes its response arithmetic;
no optimal response or successful final submission is supplied. -/
theorem actual_diagnostic_input (ω : Ω) :
    forecastInput b 9=
      (readDiagnostic ((receivedPaper (E) (opponentExecution b).initial decode ω 0).view 1)).toNat ∧
    centipedeInput b 8=
      (readDiagnostic
        ((receivedPaper (E) (opponentExecution b).initial decode ω 0).view 1)).toNat := by
  rw [(receipt_diagnostic_record P σs hs ground complete v b Q ω).2.2,
    (opponent_diagnostic_bit b).1,read_diagnostic_bit]
  exact ⟨rfl,rfl⟩

end
end MindFormal.A695LogicPaper.PaperGames
