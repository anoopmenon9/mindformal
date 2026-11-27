import MindFormal.Tools.A630PaperPrograms.BooleanPrograms

set_option linter.style.header false

/-! Literal unary paper for CR11.3; the installed F3 encoding proof is
instantiated at this program and its printed register/span constants. -/
namespace MindFormal.A630PaperPrograms.MT
open A595Paper

abbrev program := A630PaperPrograms.program Test.mt
/-! The literal unary encoding of the installed 73-gate list. Recipes
describe initial paper construction only; the machine alphabet is `Cell`
and the physical world never evaluates a recipe or an address. -/

inductive CellRecipe where
  | literal (atom : Atom)
  | register (number : ℕ)
  deriving DecidableEq

def CellRecipe.read (memory : Registers) : CellRecipe → Atom
  | .literal atom => atom
  | .register r => registerAtom (memory r)

def fixedAddressNat (g j : ℕ) : ℕ :=
  if j = 0 then (program.getD g (0, 0)).1
  else if j = 1 then (program.getD g (0, 0)).2 else 2 + g

def fixedAddress (g : ℕ) (j : Fin 3) : ℕ := fixedAddressNat g j.val
def fixedReg (r : ℕ) : ℤ := 4 + 79 * r
def fixedInstruction (g : ℕ) : ℤ := 5929 + 233 * g
def fixedField (g : ℕ) (j : Fin 3) : ℤ := fixedInstruction g + 1 + 77 * j.val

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
  else if o = 232 then .literal .separator
  else fieldRecipe (fixedAddressNat g ((o - 1) / 77)) ((o - 1) % 77)

def fixedRecipe (z : ℕ) : CellRecipe :=
  if z < 3 then .literal .blank
  else if z = 3 then .literal .bank
  else if z < 5929 then registerRecipe ((z - 4) / 79) ((z - 4) % 79)
  else if z < 22938 then instructionRecipe ((z - 5929) / 233) ((z - 5929) % 233)
  else if z = 22938 then .literal .finish else .literal .blank

def fixedData (memory : Registers) (z : ℤ) : Atom :=
  if z < 0 then .blank else (fixedRecipe z.toNat).read memory

theorem fixedRecipe_register (r o : ℕ) (hr : r < 75) (ho : o < 79) :
    fixedRecipe (4 + 79 * r + o) = registerRecipe r o := by
  have h1 : ¬ 4 + 79 * r + o < 3 := by omega
  have h2 : 4 + 79 * r + o ≠ 3 := by omega
  have h3 : 4 + 79 * r + o < 5929 := by omega
  have hq : (4 + 79 * r + o - 4) / 79 = r := by omega
  have hm : (4 + 79 * r + o - 4) % 79 = o := by omega
  simp only [fixedRecipe, h1, h2, h3, ↓reduceIte, hq, hm]

theorem fixedRecipe_instruction (g o : ℕ) (hg : g < 73) (ho : o < 233) :
    fixedRecipe (5929 + 233 * g + o) = instructionRecipe g o := by
  have h1 : ¬ 5929 + 233 * g + o < 3 := by omega
  have h2 : 5929 + 233 * g + o ≠ 3 := by omega
  have h3 : ¬ 5929 + 233 * g + o < 5929 := by omega
  have h4 : 5929 + 233 * g + o < 22938 := by omega
  have hq : (5929 + 233 * g + o - 5929) / 233 = g := by omega
  have hm : (5929 + 233 * g + o - 5929) % 233 = o := by omega
  simp only [fixedRecipe, h1, h2, h3, h4, ↓reduceIte, hq, hm]

theorem instructionRecipe_field (g : ℕ) (j : Fin 3) (o : ℕ) (ho : o < 77) :
    instructionRecipe g (1 + 77 * j.val + o) = fieldRecipe (fixedAddress g j) o := by
  have hj := j.isLt
  have h0 : 1 + 77 * j.val + o ≠ 0 := by omega
  have h1 : 1 + 77 * j.val + o ≠ 232 := by omega
  have hq : (1 + 77 * j.val + o - 1) / 77 = j.val := by omega
  have hm : (1 + 77 * j.val + o - 1) % 77 = o := by omega
  simp only [instructionRecipe, h0, h1, ↓reduceIte, hq, hm, fixedAddress]

theorem fixedData_register (memory : Registers) (r o : ℕ) (hr : r < 75) (ho : o < 79) :
    fixedData memory (fixedReg r + o) = (registerRecipe r o).read memory := by
  have hz : ¬ fixedReg r + (o : ℤ) < 0 := by dsimp [fixedReg]; omega
  have he : (fixedReg r + (o : ℤ)).toNat = 4 + 79 * r + o := by dsimp [fixedReg]; omega
  simp only [fixedData, hz, ↓reduceIte, he, fixedRecipe_register r o hr ho]

theorem fixedData_instruction (memory : Registers) (g o : ℕ) (hg : g < 73) (ho : o < 233) :
    fixedData memory (fixedInstruction g + o) = (instructionRecipe g o).read memory := by
  have hz : ¬ fixedInstruction g + (o : ℤ) < 0 := by dsimp [fixedInstruction]; omega
  have he : (fixedInstruction g + (o : ℤ)).toNat = 5929 + 233 * g + o := by
    dsimp [fixedInstruction]; omega
  simp only [fixedData, hz, ↓reduceIte, he, fixedRecipe_instruction g o hg ho]

theorem fixedData_field (memory : Registers) (g : ℕ) (j : Fin 3) (o : ℕ)
    (hg : g < 73) (ho : o < 77) :
    fixedData memory (fixedField g j + o) = (fieldRecipe (fixedAddress g j) o).read memory := by
  have hj := j.isLt
  have he : fixedField g j + (o : ℤ) = fixedInstruction g + ((1 + 77 * j.val + o : ℕ) : ℤ) := by
    dsimp [fixedField]; omega
  rw [he, fixedData_instruction memory g _ hg (by omega), instructionRecipe_field g j o ho]

theorem topological_get (gs : List MindFormal.A630PaperPrograms.Gate) (n k : ℕ)
    (ht : MindFormal.A630PaperPrograms.topological gs n = true) (hk : k < gs.length) :
    (gs.getD k (0, 0)).1 < n + k ∧ (gs.getD k (0, 0)).2 < n + k := by
  induction gs generalizing n k with
  | nil => simp at hk
  | cons g gs ih =>
    simp only [MindFormal.A630PaperPrograms.topological, Bool.and_eq_true, decide_eq_true_eq] at ht
    cases k with
    | zero => simpa using ht.1
    | succ k =>
      have hnext := ih (n + 1) k ht.2 (by simpa using hk)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hnext

theorem fixed_sources_topological (g : ℕ) (hg : g < 73) :
    fixedAddress g 0 < 2 + g ∧ fixedAddress g 1 < 2 + g := by
  have h := topological_get program 2 g (program_topological .mt)
    (by simpa only [program, program_length .mt, gateCount] using hg)
  simpa only [fixedAddress, fixedAddressNat, Fin.val_zero, Fin.val_one, ↓reduceIte,
    Nat.one_ne_zero] using h

theorem fixed_address_bound (g : ℕ) (j : Fin 3) (hg : g < 73) : fixedAddress g j < 75 := by
  have hs := fixed_sources_topological g hg
  fin_cases j
  · change fixedAddress g 0 < 75
    omega
  · change fixedAddress g 1 < 75
    omega
  · change 2 + g < 75
    omega

theorem fixed_field_tag (memory : Registers) (g : ℕ) (j : Fin 3) (hg : g < 73) :
    fixedData memory (fixedField g j) = .field := by
  simpa [fieldRecipe, CellRecipe.read] using fixedData_field memory g j 0 hg (by omega)

theorem fixed_field (memory : Registers) (g : ℕ) (j : Fin 3) (hg : g < 73) :
    UnaryField (fixedData memory) (fixedField g j) (fixedAddress g j) := by
  have ha := fixed_address_bound g j hg
  constructor
  · intro k hk
    have he : fixedField g j + (k : ℤ) + 1 = fixedField g j + ((k + 1 : ℕ) : ℤ) := by omega
    rw [he, fixedData_field memory g j (k + 1) hg (by omega)]
    simp [fieldRecipe, show k + 1 ≤ fixedAddress g j by omega, CellRecipe.read]
  · have he : fixedField g j + (fixedAddress g j : ℤ) + 1 =
        fixedField g j + ((fixedAddress g j + 1 : ℕ) : ℤ) := by omega
    rw [he, fixedData_field memory g j (fixedAddress g j + 1) hg (by omega)]
    simp [fieldRecipe, CellRecipe.read]

theorem registerAtom_not_stroke (v : Option Bool) : registerAtom v ≠ .stroke := by
  cases v <;> simp [registerAtom]

theorem fixed_register_tag (memory : Registers) (r : ℕ) (hr : r < 75) :
    fixedData memory (fixedReg r) = .register := by
  simpa [registerRecipe, CellRecipe.read] using fixedData_register memory r 0 hr (by omega)

theorem fixed_register_read (memory : Registers) (r : ℕ) (hr : r < 75) :
    fixedData memory (fixedReg r + r + 1) = registerAtom (memory r) := by
  have he : fixedReg r + (r : ℤ) + 1 = fixedReg r + ((r + 1 : ℕ) : ℤ) := by omega
  rw [he, fixedData_register memory r (r + 1) hr (by omega)]
  simp [registerRecipe, CellRecipe.read]

theorem fixed_register_field (memory : Registers) (r : ℕ) (hr : r < 75) :
    UnaryField (fixedData memory) (fixedReg r) r := by
  constructor
  · intro k hk
    have he : fixedReg r + (k : ℤ) + 1 = fixedReg r + ((k + 1 : ℕ) : ℤ) := by omega
    rw [he, fixedData_register memory r (k + 1) hr (by omega)]
    simp [registerRecipe, show k + 1 ≤ r by omega, CellRecipe.read]
  · rw [fixed_register_read memory r hr]
    exact registerAtom_not_stroke _

theorem registerRecipe_no_instruction (memory : Registers) (r o : ℕ) :
    (registerRecipe r o).read memory ≠ .instruction := by
  simp only [registerRecipe]
  split_ifs <;> simp only [CellRecipe.read] <;> try decide
  cases memory r <;> simp [registerAtom]

theorem registerRecipe_no_register (memory : Registers) (r o : ℕ) (ho : o ≠ 0) :
    (registerRecipe r o).read memory ≠ .register := by
  simp only [registerRecipe, ho, ↓reduceIte]
  split_ifs <;> simp only [CellRecipe.read] <;> try decide
  cases memory r <;> simp [registerAtom]

theorem fixed_register_chain (memory : Registers) :
    RegisterChain (fixedData memory) fixedReg 75 := by
  refine ⟨?_, fixed_register_tag memory, fixed_register_field memory, ?_, ?_⟩
  · intro r hr
    dsimp [fixedReg]
    omega
  · intro r hr
    dsimp [fixedReg]
    omega
  · intro r hr z hz hlo
    have ho : (z - fixedReg r).toNat < 79 := by dsimp [fixedReg] at *; omega
    have hn : (z - fixedReg r).toNat ≠ 0 := by omega
    have he : z = fixedReg r + ((z - fixedReg r).toNat : ℤ) := by omega
    rw [he, fixedData_register memory r _ (by omega) ho]
    exact ⟨registerRecipe_no_register memory r _ hn, registerRecipe_no_instruction memory r _⟩

theorem fieldRecipe_not_slot (address o r : ℕ) : fieldRecipe address o ≠ .register r := by
  unfold fieldRecipe
  split_ifs <;> intro h <;> cases h

theorem instructionRecipe_not_slot (g o r : ℕ) : instructionRecipe g o ≠ .register r := by
  unfold instructionRecipe
  split_ifs <;> try { intro h; cases h }
  exact fieldRecipe_not_slot _ _ _

theorem registerRecipe_slot (r o s : ℕ) :
    registerRecipe r o = .register s ↔ o = r + 1 ∧ s = r := by
  by_cases h0 : o = 0
  · simp [registerRecipe, h0]
  by_cases hlo : o ≤ r
  · simp [registerRecipe, h0, hlo, show o ≠ r + 1 by omega]
  by_cases hs : o = r + 1
  · simp [registerRecipe, hs, eq_comm]
  by_cases hsep : o = r + 2
  · simp [registerRecipe, hsep]
  · simp [registerRecipe, h0, hlo, hs, hsep]

theorem fixedRecipe_slot (z r : ℕ) :
    fixedRecipe z = .register r ↔ r < 75 ∧ z = 5 + 80 * r := by
  constructor
  · intro h
    by_cases hsmall : z < 3
    · simp only [fixedRecipe, hsmall, ↓reduceIte] at h
      cases h
    by_cases hbank : z = 3
    · simp only [fixedRecipe, hbank, ↓reduceIte] at h
      cases h
    by_cases hreg : z < 5929
    · have hs : registerRecipe ((z - 4) / 79) ((z - 4) % 79) = .register r := by
        simpa only [fixedRecipe, hsmall, hbank, hreg, ↓reduceIte] using h
      obtain ⟨he, hr⟩ := (registerRecipe_slot _ _ _).1 hs
      constructor <;> omega
    by_cases hinst : z < 22938
    · have hs : instructionRecipe ((z - 5929) / 233) ((z - 5929) % 233) = .register r := by
        simpa only [fixedRecipe, hsmall, hbank, hreg, hinst, ↓reduceIte] using h
      exact False.elim (instructionRecipe_not_slot _ _ _ hs)
    by_cases hend : z = 22938
    · simp only [fixedRecipe, hend, ↓reduceIte] at h
      cases h
    · simp only [fixedRecipe, hsmall, hbank, hreg, hinst, hend, ↓reduceIte] at h
      cases h
  · rintro ⟨hr, hz⟩
    have he : z = 4 + 79 * r + (r + 1) := by omega
    rw [he, fixedRecipe_register r (r + 1) hr (by omega)]
    simp [registerRecipe]

theorem fixedData_write (memory : Registers) (r : ℕ) (hr : r < 75) (bit : Bool) :
    Function.update (fixedData memory) (fixedReg r + r + 1) (.bit bit) =
      fixedData (Function.update memory r (some bit)) := by
  funext z
  by_cases hz : z = fixedReg r + r + 1
  · subst z
    rw [Function.update_self, fixed_register_read _ r hr]
    simp [registerAtom]
  · rw [Function.update_of_ne hz]
    unfold fixedData
    split_ifs with hneg
    · rfl
    · cases he : fixedRecipe z.toNat with
      | literal atom => rfl
      | register s =>
        have hs : s ≠ r := by
          intro hsr
          subst s
          have hslot := (fixedRecipe_slot z.toNat r).1 he
          dsimp [fixedReg] at hz
          omega
        simp only [CellRecipe.read, Function.update_of_ne hs]

theorem fieldRecipe_no_bank (memory : Registers) (address o : ℕ) :
    (fieldRecipe address o).read memory ≠ .bank := by
  unfold fieldRecipe
  split_ifs <;> simp only [CellRecipe.read] <;> decide

theorem registerRecipe_no_bank (memory : Registers) (r o : ℕ) :
    (registerRecipe r o).read memory ≠ .bank := by
  unfold registerRecipe
  split_ifs <;> simp only [CellRecipe.read] <;> try decide
  cases memory r <;> simp [registerAtom]

theorem instructionRecipe_no_bank (memory : Registers) (g o : ℕ) :
    (instructionRecipe g o).read memory ≠ .bank := by
  unfold instructionRecipe
  split_ifs <;> simp only [CellRecipe.read] <;> try decide
  exact fieldRecipe_no_bank _ _ _

theorem fixedRecipe_bank (memory : Registers) (z : ℕ) :
    (fixedRecipe z).read memory = .bank ↔ z = 3 := by
  by_cases hz : z = 3
  · subst z
    norm_num [fixedRecipe, CellRecipe.read]
  · constructor
    · intro h
      by_cases hsmall : z < 3
      · simp only [fixedRecipe, hsmall, ↓reduceIte, CellRecipe.read] at h
        cases h
      by_cases hreg : z < 5929
      · apply False.elim
        apply registerRecipe_no_bank memory ((z - 4) / 79) ((z - 4) % 79)
        simpa only [fixedRecipe, hsmall, hz, hreg, ↓reduceIte] using h
      by_cases hinst : z < 22938
      · apply False.elim
        apply instructionRecipe_no_bank memory ((z - 5929) / 233) ((z - 5929) % 233)
        simpa only [fixedRecipe, hsmall, hz, hreg, hinst, ↓reduceIte] using h
      by_cases hend : z = 22938
      · simp only [fixedRecipe, hend, ↓reduceIte, CellRecipe.read] at h
        cases h
      · simp only [fixedRecipe, hsmall, hz, hreg, hinst, hend, ↓reduceIte, CellRecipe.read] at h
        cases h
    · exact False.elim ∘ hz

theorem fixedData_bank (memory : Registers) (z : ℤ) : fixedData memory z = .bank ↔ z = 3 := by
  unfold fixedData
  split_ifs with hn
  · constructor
    · intro h
      cases h
    · intro h
      omega
  · rw [fixedRecipe_bank]
    omega

theorem fieldRecipe_read_shape (memory : Registers) (a o : ℕ) :
    (fieldRecipe a o).read memory = .field ∨ (fieldRecipe a o).read memory = .stroke ∨
      (fieldRecipe a o).read memory = .separator ∨ (fieldRecipe a o).read memory = .blank := by
  unfold fieldRecipe
  split_ifs <;> simp [CellRecipe.read]

theorem fieldRecipe_not_instruction (memory : Registers) (a o : ℕ) :
    (fieldRecipe a o).read memory ≠ .instruction := by
  rcases fieldRecipe_read_shape memory a o with h | h | h | h <;> rw [h] <;> decide

theorem fieldRecipe_not_finish (memory : Registers) (a o : ℕ) :
    (fieldRecipe a o).read memory ≠ .finish := by
  rcases fieldRecipe_read_shape memory a o with h | h | h | h <;> rw [h] <;> decide

theorem fieldRecipe_not_field (memory : Registers) (a o : ℕ) (ho : o ≠ 0) :
    (fieldRecipe a o).read memory ≠ .field := by
  simp only [fieldRecipe, ho, ↓reduceIte]
  split_ifs <;> simp only [CellRecipe.read] <;> decide

theorem instructionRecipe_not_instruction (memory : Registers) (g o : ℕ) (ho : o ≠ 0) :
    (instructionRecipe g o).read memory ≠ .instruction := by
  simp only [instructionRecipe, ho, ↓reduceIte]
  split_ifs
  · change Atom.separator ≠ Atom.instruction
    decide
  · exact fieldRecipe_not_instruction _ _ _

theorem instructionRecipe_not_finish (memory : Registers) (g o : ℕ) :
    (instructionRecipe g o).read memory ≠ .finish := by
  unfold instructionRecipe
  split_ifs <;> simp only [CellRecipe.read] <;> try decide
  exact fieldRecipe_not_finish _ _ _

theorem fixed_instruction_tag (memory : Registers) (g : ℕ) (hg : g < 73) :
    fixedData memory (fixedInstruction g) = .instruction := by
  simpa [instructionRecipe, CellRecipe.read] using fixedData_instruction memory g 0 hg (by omega)

theorem fixed_instruction_gap (memory : Registers) (g : ℕ) (hg : g < 73) (z : ℤ)
    (hz : fixedInstruction g + 1 ≤ z) (hnext : z < fixedInstruction (g + 1)) :
    fixedData memory z ≠ .instruction ∧ fixedData memory z ≠ .finish := by
  have ho : (z - fixedInstruction g).toNat < 233 := by dsimp [fixedInstruction] at *; omega
  have hn : (z - fixedInstruction g).toNat ≠ 0 := by omega
  have he : z = fixedInstruction g + ((z - fixedInstruction g).toNat : ℤ) := by omega
  rw [he, fixedData_instruction memory g _ hg ho]
  exact ⟨instructionRecipe_not_instruction memory g _ hn, instructionRecipe_not_finish memory g _⟩

theorem fixed_field_interior (memory : Registers) (g : ℕ) (j : Fin 3) (hg : g < 73)
    (z : ℤ) (hz : fixedField g j < z) (hnext : z < fixedField g j + 77) :
    fixedData memory z ≠ .field := by
  have ho : (z - fixedField g j).toNat < 77 := by omega
  have hn : (z - fixedField g j).toNat ≠ 0 := by omega
  have he : z = fixedField g j + ((z - fixedField g j).toNat : ℤ) := by omega
  rw [he, fixedData_field memory g j _ hg ho]
  exact fieldRecipe_not_field memory _ _ hn

theorem fixed_last_field_gap (memory : Registers) (g : ℕ) (hg : g < 73) (z : ℤ)
    (hz : fixedField g 2 < z) (hnext : z ≤ fixedInstruction (g + 1) - 1) :
    fixedData memory z ≠ .field := by
  by_cases he : z = fixedInstruction g + 232
  · rw [he]
    change fixedData memory (fixedInstruction g + ((232 : ℕ) : ℤ)) ≠ .field
    rw [fixedData_instruction memory g 232 hg (by omega)]
    norm_num [instructionRecipe, CellRecipe.read]
  · apply fixed_field_interior memory g 2 hg z hz
    dsimp [fixedField, fixedInstruction] at *
    norm_num at *
    omega

theorem fixed_first_gap (memory : Registers) (z : ℤ) (hz : 3 ≤ z)
    (hfirst : z < fixedInstruction 0) : fixedData memory z ≠ .instruction := by
  by_cases he : z = 3
  · subst z
    norm_num [fixedData, fixedRecipe, CellRecipe.read]
  · have hn : ¬ z < 0 := by omega
    have h0 : ¬ z.toNat < 3 := by omega
    have h3 : z.toNat ≠ 3 := by omega
    have hp : z.toNat < 5929 := by dsimp [fixedInstruction] at hfirst; omega
    simp only [fixedData, hn, ↓reduceIte, fixedRecipe, h0, h3, hp]
    exact registerRecipe_no_instruction _ _ _

theorem fixed_end_tag (memory : Registers) : fixedData memory (fixedInstruction 73) = .finish := by
  norm_num [fixedInstruction, fixedData, fixedRecipe, CellRecipe.read]

theorem fixed_instruction_fields (memory : Registers) (g : ℕ) (hg : g < 73) :
    InstructionFields (fixedData memory) fixedReg 75 22945 (fixedField g) (fixedAddress g) := by
  refine ⟨fun j ↦ fixed_field memory g j hg, fun j ↦ fixed_field_tag memory g j hg,
    fun j ↦ fixed_address_bound g j hg, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j r hr
    have hj := j.isLt
    dsimp [fixedReg, fixedField, fixedInstruction]
    omega
  · intro j
    have ha := fixed_address_bound g j hg
    have hj := j.isLt
    dsimp [fixedField, fixedInstruction]
    omega
  · norm_num [fixedField]
  · norm_num [fixedField]
  · intro z hz hlo
    apply fixed_field_interior memory g 0 hg z (by omega)
    dsimp [fixedField] at *
    norm_num at *
    omega
  · intro z hz hlo
    apply fixed_field_interior memory g 1 hg z (by omega)
    dsimp [fixedField] at *
    norm_num at *
    omega

/-- The actual printed program, unary register layout, and exact resource
constants instantiate every local data condition of the shared interpreter. -/
def fixedLayout : CodeLayout 75 73 22945 where
  reg := fixedReg
  instruction := fixedInstruction
  fieldPos := fixedField
  address := fixedAddress
  data := fixedData
  register_bound := by omega
  register_zero := by norm_num [fixedReg]
  bank := fixed_register_chain
  bank_unique := fixedData_bank
  fields := fixed_instruction_fields
  read := fixed_register_read
  write := fixedData_write
  first_lower := by norm_num [fixedInstruction]
  first_gap := fixed_first_gap
  instruction_tag := fixed_instruction_tag
  first_field := by intro g hg; norm_num [fixedField]
  last_field_lower := by intro g hg; norm_num [fixedField]; omega
  instruction_order := by intro g hg; dsimp [fixedInstruction]; omega
  instruction_gap := fixed_instruction_gap
  instruction_span := by intro g hg; dsimp [fixedInstruction]; omega
  end_tag := fixed_end_tag
  last_field_upper := by intro g hg; norm_num [fixedField, fixedInstruction]; omega
  last_field_gap := fixed_last_field_gap

theorem fixed_output_address : fixedLayout.address 72 2 = 74 := rfl

theorem fixed_program_size : 75 * (75 + 4) + 73 * (3 * 75 + 8) + 0 + 1 + 10 = 22945 := by
  norm_num

theorem fixed_encoding_blank_outside (memory : Registers) (z : ℤ)
    (hz : z < 0 ∨ 22945 ≤ z) : fixedData memory z = .blank := by
  rcases hz with hn | hp
  · simp only [fixedData, hn, ↓reduceIte]
  · have hn : ¬ z < 0 := by omega
    have h0 : ¬ z.toNat < 3 := by omega
    have h3 : z.toNat ≠ 3 := by omega
    have hr : ¬ z.toNat < 5929 := by omega
    have hi : ¬ z.toNat < 22938 := by omega
    have he : z.toNat ≠ 22938 := by omega
    simp only [fixedData, hn, ↓reduceIte, fixedRecipe, h0, h3, hr, hi, he, CellRecipe.read]

end MindFormal.A630PaperPrograms.MT
