import MindFormal.Tools.A695LogicPaper.StrategyCompilation
import MindFormal.Tools.A695LogicPaper.ScannedInput
import MindFormal.Tools.A695LogicPaper.FixedDeadline
import MindFormal.Tools.A695LogicPaper.TapeWords

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000

namespace MindFormal.A695LogicPaper.IntegerProgram.StrategyInput
noncomputable section
open A595Paper BooleanArithmetic GenericPaper RandomInput

variable {m n : ℕ} (table : Fin (m+1) → Fin (n+1) → ℚ) (Q digits attempts : ℕ)

def physicalProgram : Program :=
  inputProgram (compiled table Q digits attempts).code
    (compiled table Q digits attempts).placement.fresh

def initialMemory : Memory :=
  InputBank.memory (width table Q digits attempts) digits attempts (countRegs m n attempts)
    (value table Q attempts)

def initialTape : Tape Symbol :=
  (physicalProgram table Q digits attempts).initialRandomTape
    (initialMemory table Q digits attempts) (InputBank.marked digits attempts)

def deadline : ℕ := (physicalProgram table Q digits attempts).commandCap (attempts*digits)-1

def scanBits (u : ℕ → Bool) : Fin (attempts*digits) → Bool :=
  fun k ↦ u (InputBank.drawTime (width table Q digits attempts) digits attempts
    (countRegs m n attempts) (physicalProgram table Q digits attempts).description
    (value table Q attempts) k.val)

theorem scanned_memory (u : ℕ → Bool) :
    (physicalProgram table Q digits attempts).description.scannedMemory u 0
      (initialMemory table Q digits attempts) (InputBank.marked digits attempts)=
        sampledMemory table Q digits attempts (scanBits table Q digits attempts u) :=
  InputBank.scanned_filled _ _ _ _ _ _ _

theorem output_register_bound (r : ℕ) (i : Fin (width table Q digits attempts+1)) :
    (compiled table Q digits attempts).placement.words r i<
      (physicalProgram table Q digits attempts).registers :=
  (compiled_words_bound table Q digits attempts r i).trans_le (le_max_right _ _)

theorem completed_output (hQ : 0<Q) (bits : Fin (attempts*digits) → Bool) (bit : Bool) :
    let accepted := SecurityProgram.firstAccepted Q
      (SecurityProgram.blocksEquiv digits attempts bits)
    ∀ i,wordValue (fun j ↦ readMemory (physicalProgram table Q digits attempts).description
      ((physicalProgram table Q digits attempts).completedTape
        (run (compiled table Q digits attempts).code (sampledMemory table Q digits attempts bits))
        bit) ((compiled table Q digits attempts).placement.words
          ((assembly m n Q attempts).result i) j))=
        ![sampleState accepted 0,sampleState accepted 1,
          (SecurityProgram.selectCount (SecurityProgram.optimize table Q)
            (accepted.getD 0)).val] i := by
  dsimp only
  intro i
  have he : (fun j ↦ readMemory (physicalProgram table Q digits attempts).description
      ((physicalProgram table Q digits attempts).completedTape
        (run (compiled table Q digits attempts).code (sampledMemory table Q digits attempts bits))
        bit) ((compiled table Q digits attempts).placement.words
          ((assembly m n Q attempts).result i) j))=
        fun j ↦ run (compiled table Q digits attempts).code
          (sampledMemory table Q digits attempts bits)
            ((compiled table Q digits attempts).placement.words
              ((assembly m n Q attempts).result i) j) := by
    funext j
    exact completed_read _ _ _ _ (output_register_bound table Q digits attempts _ j)
  rw [he]
  exact compiled_output table Q digits attempts hQ bits i

/-- All bit streams run the same finite native scan/NOR/Done machinery.
The final bank is the actual bank written by that run, and padding and
all returns are included in the declared deadline. -/
theorem physical_run (hQ : 0<Q) (u : ℕ → Bool) :
    ∃ bit,execute u 0 (deadline table Q digits attempts) (initialTape table Q digits attempts)=
      (physicalProgram table Q digits attempts).completedTape
        (run (compiled table Q digits attempts).code
          (sampledMemory table Q digits attempts (scanBits table Q digits attempts u))) bit := by
  obtain ⟨bit,_,he,_⟩ := (physicalProgram table Q digits attempts).complete_random_fixed u
    (initialMemory table Q digits attempts) (InputBank.marked digits attempts)
    (InputBank.marked_zero _ _) (compiled_positive table Q digits attempts hQ) (attempts*digits)
  rw [scanned_memory] at he
  exact ⟨bit,he⟩

theorem physical_output (hQ : 0<Q) (u : ℕ → Bool) :
    let accepted := SecurityProgram.firstAccepted Q
      (SecurityProgram.blocksEquiv digits attempts (scanBits table Q digits attempts u))
    ∀ i,wordValue (fun j ↦ readMemory (physicalProgram table Q digits attempts).description
      (execute u 0 (deadline table Q digits attempts) (initialTape table Q digits attempts))
      ((compiled table Q digits attempts).placement.words ((assembly m n Q attempts).result i) j))=
        ![sampleState accepted 0,sampleState accepted 1,
          (SecurityProgram.selectCount (SecurityProgram.optimize table Q)
            (accepted.getD 0)).val] i := by
  dsimp only
  intro i
  obtain ⟨bit,he⟩ := physical_run table Q digits attempts hQ u
  rw [he]
  exact completed_output table Q digits attempts hQ _ bit i

theorem physical_draw_cap (hQ : 0<Q) (u : ℕ → Bool) :
    ((Finset.range (deadline table Q digits attempts)).filter (fun k ↦
      (PrivatePaper.idealTape (initialTape table Q digits attempts) drawView bitGlyph
        (.write 1 ((initialTape table Q digits attempts).view 1)) RandomInput.table u k).view=
          drawView)).card≤
          attempts*digits :=
  (physicalProgram table Q digits attempts).private_draw_cap u
    (initialMemory table Q digits attempts) (InputBank.marked digits attempts) (attempts*digits)
    (InputBank.marked_zero _ _) (compiled_positive table Q digits attempts hQ)
    (InputBank.marked_support _ _)

end
end MindFormal.A695LogicPaper.IntegerProgram.StrategyInput
