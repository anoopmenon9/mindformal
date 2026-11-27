import MindFormal.Tools.A595Paper.ProgramComplete
import MindFormal.Chapters.Ch10.L82.ProgramData

set_option linter.style.header false

/-! The literal unary encoding of the installed 197-gate list. Recipes
describe initial paper construction only; the machine alphabet is `Cell`
and the physical world never evaluates a recipe or an address. -/
namespace MindFormal.A595Paper

inductive CellRecipe where
  | literal (atom : Atom)
  | register (number : ℕ)
  deriving DecidableEq

def CellRecipe.read (memory : Registers) : CellRecipe → Atom
  | .literal atom => atom
  | .register r => registerAtom (memory r)

def fixedAddressNat (g j : ℕ) : ℕ :=
  if j = 0 then (Logic.L82.Paper.program.getD g (0, 0)).1
  else if j = 1 then (Logic.L82.Paper.program.getD g (0, 0)).2 else 11 + g

def fixedAddress (g : ℕ) (j : Fin 3) : ℕ := fixedAddressNat g j.val
def fixedReg (r : ℕ) : ℤ := 4 + 212 * r
def fixedInstruction (g : ℕ) : ℤ := 44100 + 632 * g
def fixedField (g : ℕ) (j : Fin 3) : ℤ := fixedInstruction g + 1 + 210 * j.val

def registerRecipe (r o : ℕ) : CellRecipe :=
  if o = 0 then .literal .register
  else if o ≤ r then .literal .stroke
  else if o = r + 1 then .register r
  else if o = r + 2 then .literal .separator else .literal .blank

def fieldRecipe (address o : ℕ) : CellRecipe :=
  if o = 0 then .literal .field
  else if o ≤ address then .literal .stroke
  else if o = address + 1 then .literal .separator else .literal .blank

def instructionRecipe (g o : ℕ) : CellRecipe :=
  if o = 0 then .literal .instruction
  else if o = 631 then .literal .separator
  else fieldRecipe (fixedAddressNat g ((o - 1) / 210)) ((o - 1) % 210)

def fixedRecipe (z : ℕ) : CellRecipe :=
  if z < 3 then .literal .blank
  else if z = 3 then .literal .bank
  else if z < 44100 then registerRecipe ((z - 4) / 212) ((z - 4) % 212)
  else if z < 168604 then instructionRecipe ((z - 44100) / 632) ((z - 44100) % 632)
  else if z = 168604 then .literal .finish else .literal .blank

def fixedData (memory : Registers) (z : ℤ) : Atom :=
  if z < 0 then .blank else (fixedRecipe z.toNat).read memory

theorem fixedRecipe_register (r o : ℕ) (hr : r < 208) (ho : o < 212) :
    fixedRecipe (4 + 212 * r + o) = registerRecipe r o := by
  have h1 : ¬ 4 + 212 * r + o < 3 := by omega
  have h2 : 4 + 212 * r + o ≠ 3 := by omega
  have h3 : 4 + 212 * r + o < 44100 := by omega
  have hq : (4 + 212 * r + o - 4) / 212 = r := by omega
  have hm : (4 + 212 * r + o - 4) % 212 = o := by omega
  simp only [fixedRecipe, h1, h2, h3, ↓reduceIte, hq, hm]

theorem fixedRecipe_instruction (g o : ℕ) (hg : g < 197) (ho : o < 632) :
    fixedRecipe (44100 + 632 * g + o) = instructionRecipe g o := by
  have h1 : ¬ 44100 + 632 * g + o < 3 := by omega
  have h2 : 44100 + 632 * g + o ≠ 3 := by omega
  have h3 : ¬ 44100 + 632 * g + o < 44100 := by omega
  have h4 : 44100 + 632 * g + o < 168604 := by omega
  have hq : (44100 + 632 * g + o - 44100) / 632 = g := by omega
  have hm : (44100 + 632 * g + o - 44100) % 632 = o := by omega
  simp only [fixedRecipe, h1, h2, h3, h4, ↓reduceIte, hq, hm]

theorem instructionRecipe_field (g : ℕ) (j : Fin 3) (o : ℕ) (ho : o < 210) :
    instructionRecipe g (1 + 210 * j.val + o) = fieldRecipe (fixedAddress g j) o := by
  have hj := j.isLt
  have h0 : 1 + 210 * j.val + o ≠ 0 := by omega
  have h1 : 1 + 210 * j.val + o ≠ 631 := by omega
  have hq : (1 + 210 * j.val + o - 1) / 210 = j.val := by omega
  have hm : (1 + 210 * j.val + o - 1) % 210 = o := by omega
  simp only [instructionRecipe, h0, h1, ↓reduceIte, hq, hm, fixedAddress]

theorem fixedData_register (memory : Registers) (r o : ℕ) (hr : r < 208) (ho : o < 212) :
    fixedData memory (fixedReg r + o) = (registerRecipe r o).read memory := by
  have hz : ¬ fixedReg r + (o : ℤ) < 0 := by dsimp [fixedReg]; omega
  have he : (fixedReg r + (o : ℤ)).toNat = 4 + 212 * r + o := by dsimp [fixedReg]; omega
  simp only [fixedData, hz, ↓reduceIte, he, fixedRecipe_register r o hr ho]

theorem fixedData_instruction (memory : Registers) (g o : ℕ) (hg : g < 197) (ho : o < 632) :
    fixedData memory (fixedInstruction g + o) = (instructionRecipe g o).read memory := by
  have hz : ¬ fixedInstruction g + (o : ℤ) < 0 := by dsimp [fixedInstruction]; omega
  have he : (fixedInstruction g + (o : ℤ)).toNat = 44100 + 632 * g + o := by
    dsimp [fixedInstruction]; omega
  simp only [fixedData, hz, ↓reduceIte, he, fixedRecipe_instruction g o hg ho]

theorem fixedData_field (memory : Registers) (g : ℕ) (j : Fin 3) (o : ℕ)
    (hg : g < 197) (ho : o < 210) :
    fixedData memory (fixedField g j + o) = (fieldRecipe (fixedAddress g j) o).read memory := by
  have hj := j.isLt
  have he : fixedField g j + (o : ℤ) = fixedInstruction g + ((1 + 210 * j.val + o : ℕ) : ℤ) := by
    dsimp [fixedField]; omega
  rw [he, fixedData_instruction memory g _ hg (by omega), instructionRecipe_field g j o ho]

end MindFormal.A595Paper
