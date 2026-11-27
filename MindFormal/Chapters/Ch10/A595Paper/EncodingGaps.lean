import MindFormal.Chapters.Ch10.A595Paper.EncodingSlots

set_option linter.style.header false

namespace MindFormal.A595Paper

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

theorem fixed_instruction_tag (memory : Registers) (g : ℕ) (hg : g < 197) :
    fixedData memory (fixedInstruction g) = .instruction := by
  simpa [instructionRecipe, CellRecipe.read] using fixedData_instruction memory g 0 hg (by omega)

theorem fixed_instruction_gap (memory : Registers) (g : ℕ) (hg : g < 197) (z : ℤ)
    (hz : fixedInstruction g + 1 ≤ z) (hnext : z < fixedInstruction (g + 1)) :
    fixedData memory z ≠ .instruction ∧ fixedData memory z ≠ .finish := by
  have ho : (z - fixedInstruction g).toNat < 632 := by dsimp [fixedInstruction] at *; omega
  have hn : (z - fixedInstruction g).toNat ≠ 0 := by omega
  have he : z = fixedInstruction g + ((z - fixedInstruction g).toNat : ℤ) := by omega
  rw [he, fixedData_instruction memory g _ hg ho]
  exact ⟨instructionRecipe_not_instruction memory g _ hn, instructionRecipe_not_finish memory g _⟩

theorem fixed_field_interior (memory : Registers) (g : ℕ) (j : Fin 3) (hg : g < 197)
    (z : ℤ) (hz : fixedField g j < z) (hnext : z < fixedField g j + 210) :
    fixedData memory z ≠ .field := by
  have ho : (z - fixedField g j).toNat < 210 := by omega
  have hn : (z - fixedField g j).toNat ≠ 0 := by omega
  have he : z = fixedField g j + ((z - fixedField g j).toNat : ℤ) := by omega
  rw [he, fixedData_field memory g j _ hg ho]
  exact fieldRecipe_not_field memory _ _ hn

theorem fixed_last_field_gap (memory : Registers) (g : ℕ) (hg : g < 197) (z : ℤ)
    (hz : fixedField g 2 < z) (hnext : z ≤ fixedInstruction (g + 1) - 1) :
    fixedData memory z ≠ .field := by
  by_cases he : z = fixedInstruction g + 631
  · rw [he]
    change fixedData memory (fixedInstruction g + ((631 : ℕ) : ℤ)) ≠ .field
    rw [fixedData_instruction memory g 631 hg (by omega)]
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
    have hp : z.toNat < 44100 := by dsimp [fixedInstruction] at hfirst; omega
    simp only [fixedData, hn, ↓reduceIte, fixedRecipe, h0, h3, hp]
    exact registerRecipe_no_instruction _ _ _

theorem fixed_end_tag (memory : Registers) : fixedData memory (fixedInstruction 197) = .finish := by
  norm_num [fixedInstruction, fixedData, fixedRecipe, CellRecipe.read]

end MindFormal.A595Paper
