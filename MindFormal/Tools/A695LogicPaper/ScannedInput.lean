import MindFormal.Tools.A695LogicPaper.InputWords
import MindFormal.Tools.A695LogicPaper.InputSchedule
import MindFormal.Tools.A695LogicPaper.CodeBounds

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.GenericPaper
open BooleanArithmetic

/-- The physical register bank contains all prepared words and all Draw
cells as well as every source/destination of the actual emitted gate list. -/
def inputProgram (code : List Instruction) (bank : ℕ) : Program where
  registers := max (codeBound code+1) bank
  positive := (by have h := le_max_left (codeBound code+1) bank; omega)
  code := code
  bounded := fun g hg ↦ by
    obtain ⟨hx,hy,hz⟩ := codeBound_mem code g hg
    have h := le_max_left (codeBound code+1) bank
    exact ⟨by omega,by omega,by omega⟩

end MindFormal.A695LogicPaper.GenericPaper

namespace MindFormal.A695LogicPaper.IntegerProgram.InputBank
noncomputable section
open GenericPaper A595Paper RandomInput

variable (b digits attempts countRegs : ℕ)

def drawTime (D : Description) (value : ℕ → ℕ) (k : ℕ) : ℕ :=
  D.inputTime (D.inputCells (memory b digits attempts countRegs value) (marked digits attempts))
    (k+1)

theorem drawTime_next (D : Description) (value : ℕ → ℕ) (k : ℕ) :
    drawTime b digits attempts countRegs D value k+1≤
      drawTime b digits attempts countRegs D value (k+1) :=
  by simpa only [drawTime,Nat.zero_add,Nat.add_assoc] using
    D.inputTime_next
      (D.inputCells (memory b digits attempts countRegs value) (marked digits attempts)) 0 k

/-- Literal writes populate exactly the designated candidate digits, at
their actual deterministic times in the same input scan. -/
theorem scanned_filled (D : Description) (value : ℕ → ℕ) (u : ℕ → Bool) :
    D.scannedMemory u 0 (memory b digits attempts countRegs value) (marked digits attempts)=
      filled b digits attempts countRegs value
        (fun k ↦ u (drawTime b digits attempts countRegs D value k.val)) := by
  funext a
  by_cases h : 0<a ∧ a≤attempts*digits
  · have ha : a-1+1=a := by omega
    simp [Description.scannedMemory,marked,filled,h,drawTime,ha,Description.inputTime]
  · simp [Description.scannedMemory,marked,filled,h]

theorem read_scanned (D : Description) (value : ℕ → ℕ) (u : ℕ → Bool)
    (hwidth : digits≤b+1) :
    readWords b (words b digits attempts countRegs)
      (D.scannedMemory u 0 (memory b digits attempts countRegs value) (marked digits attempts))=
        values b digits attempts countRegs value
          (fun k ↦ u (drawTime b digits attempts countRegs D value k.val)) := by
  rw [scanned_filled]
  exact read_filled b digits attempts countRegs value _ hwidth

end
end MindFormal.A695LogicPaper.IntegerProgram.InputBank
