import MindFormal.Chapters.Ch10.A595Paper.ProgramEncoding

set_option linter.style.header false

namespace MindFormal.A595Paper

theorem topological_get (gs : List Logic.L82.Paper.Gate) (n k : ℕ)
    (ht : Logic.L82.Paper.topological gs n = true) (hk : k < gs.length) :
    (gs.getD k (0, 0)).1 < n + k ∧ (gs.getD k (0, 0)).2 < n + k := by
  induction gs generalizing n k with
  | nil => simp at hk
  | cons g gs ih =>
    simp only [Logic.L82.Paper.topological, Bool.and_eq_true, decide_eq_true_eq] at ht
    cases k with
    | zero => simpa using ht.1
    | succ k =>
      have hnext := ih (n + 1) k ht.2 (by simpa using hk)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hnext

theorem fixed_sources_topological (g : ℕ) (hg : g < 197) :
    fixedAddress g 0 < 11 + g ∧ fixedAddress g 1 < 11 + g := by
  have h := topological_get Logic.L82.Paper.program 11 g Logic.L82.Paper.program_topological
    (by simpa only [Logic.L82.Paper.gate_count] using hg)
  simpa only [fixedAddress, fixedAddressNat, Fin.val_zero, Fin.val_one, ↓reduceIte,
    Nat.one_ne_zero] using h

theorem fixed_address_bound (g : ℕ) (j : Fin 3) (hg : g < 197) : fixedAddress g j < 208 := by
  have hs := fixed_sources_topological g hg
  fin_cases j
  · change fixedAddress g 0 < 208
    omega
  · change fixedAddress g 1 < 208
    omega
  · change 11 + g < 208
    omega

theorem fixed_field_tag (memory : Registers) (g : ℕ) (j : Fin 3) (hg : g < 197) :
    fixedData memory (fixedField g j) = .field := by
  simpa [fieldRecipe, CellRecipe.read] using fixedData_field memory g j 0 hg (by omega)

theorem fixed_field (memory : Registers) (g : ℕ) (j : Fin 3) (hg : g < 197) :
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

theorem fixed_register_tag (memory : Registers) (r : ℕ) (hr : r < 208) :
    fixedData memory (fixedReg r) = .register := by
  simpa [registerRecipe, CellRecipe.read] using fixedData_register memory r 0 hr (by omega)

theorem fixed_register_read (memory : Registers) (r : ℕ) (hr : r < 208) :
    fixedData memory (fixedReg r + r + 1) = registerAtom (memory r) := by
  have he : fixedReg r + (r : ℤ) + 1 = fixedReg r + ((r + 1 : ℕ) : ℤ) := by omega
  rw [he, fixedData_register memory r (r + 1) hr (by omega)]
  simp [registerRecipe, CellRecipe.read]

theorem fixed_register_field (memory : Registers) (r : ℕ) (hr : r < 208) :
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
    RegisterChain (fixedData memory) fixedReg 208 := by
  refine ⟨?_, fixed_register_tag memory, fixed_register_field memory, ?_, ?_⟩
  · intro r hr
    dsimp [fixedReg]
    omega
  · intro r hr
    dsimp [fixedReg]
    omega
  · intro r hr z hz hlo
    have ho : (z - fixedReg r).toNat < 212 := by dsimp [fixedReg] at *; omega
    have hn : (z - fixedReg r).toNat ≠ 0 := by omega
    have he : z = fixedReg r + ((z - fixedReg r).toNat : ℤ) := by omega
    rw [he, fixedData_register memory r _ (by omega) ho]
    exact ⟨registerRecipe_no_register memory r _ hn, registerRecipe_no_instruction memory r _⟩

end MindFormal.A595Paper
