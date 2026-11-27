import MindFormal.Chapters.Ch10.A595Paper.EncodingFields

set_option linter.style.header false

namespace MindFormal.A595Paper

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
    fixedRecipe z = .register r ↔ r < 208 ∧ z = 5 + 213 * r := by
  constructor
  · intro h
    by_cases hsmall : z < 3
    · simp only [fixedRecipe, hsmall, ↓reduceIte] at h
      cases h
    by_cases hbank : z = 3
    · simp only [fixedRecipe, hbank, ↓reduceIte] at h
      cases h
    by_cases hreg : z < 44100
    · have hs : registerRecipe ((z - 4) / 212) ((z - 4) % 212) = .register r := by
        simpa only [fixedRecipe, hsmall, hbank, hreg, ↓reduceIte] using h
      obtain ⟨he, hr⟩ := (registerRecipe_slot _ _ _).1 hs
      constructor <;> omega
    by_cases hinst : z < 168604
    · have hs : instructionRecipe ((z - 44100) / 632) ((z - 44100) % 632) = .register r := by
        simpa only [fixedRecipe, hsmall, hbank, hreg, hinst, ↓reduceIte] using h
      exact False.elim (instructionRecipe_not_slot _ _ _ hs)
    by_cases hend : z = 168604
    · simp only [fixedRecipe, hend, ↓reduceIte] at h
      cases h
    · simp only [fixedRecipe, hsmall, hbank, hreg, hinst, hend, ↓reduceIte] at h
      cases h
  · rintro ⟨hr, hz⟩
    have he : z = 4 + 212 * r + (r + 1) := by omega
    rw [he, fixedRecipe_register r (r + 1) hr (by omega)]
    simp [registerRecipe]

theorem fixedData_write (memory : Registers) (r : ℕ) (hr : r < 208) (bit : Bool) :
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
      by_cases hreg : z < 44100
      · apply False.elim
        apply registerRecipe_no_bank memory ((z - 4) / 212) ((z - 4) % 212)
        simpa only [fixedRecipe, hsmall, hz, hreg, ↓reduceIte] using h
      by_cases hinst : z < 168604
      · apply False.elim
        apply instructionRecipe_no_bank memory ((z - 44100) / 632) ((z - 44100) % 632)
        simpa only [fixedRecipe, hsmall, hz, hreg, hinst, ↓reduceIte] using h
      by_cases hend : z = 168604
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

end MindFormal.A595Paper
