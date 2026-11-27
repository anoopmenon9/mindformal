import MindFormal.Tools.A595Paper.AccessReturn

set_option linter.style.header false

namespace MindFormal.A595Paper

theorem RegisterChain.fetch {data : ℤ → Atom} {pos : ℕ → ℤ} {R : ℕ}
    (bank : RegisterChain data pos R) (current : Option ℤ) {a : ℤ} {m L : ℕ}
    (access : Access) (hread : ∀ bit, access ≠ .store bit)
    (source : UnaryField data a m) (hm : m < R) (hR : R ≤ L)
    (hsep : ∀ r < R, pos r + r + 1 < a) (hL : a + m + 2 ≤ L)
    (bit : Bool) (hbit : data (pos m + m + 1) = .bit bit) :
    ∃ n, n ≤ 16 * (L + 1)^3 ∧
      MachineRun norTable
        (norConfig data current (some a) none (pos 0) (.nextCandidate access)) n
        (norConfig data current none none
          (a + direction (afterSource (accessReturn access bit)).2)
          (afterSource (accessReturn access bit)).1) := by
  obtain ⟨n, hn, run⟩ := bank.search current access source hm hsep hL
  have move := matching_read_head data current a (pos m) m access
  have read := read_operand current a (pos m) m access hread bit hbit
  have clean := cleanup_access data current a (pos m) m (hsep m hm) (accessReturn access bit)
  have hb0 := bank.nonnegative m hm
  have hsep0 := hsep m hm
  have hd : ((a - (pos m + 1)).toNat : ℤ) = a - (pos m + 1) :=
    Int.toNat_of_nonneg (by omega)
  have hc : m + 1 + (a - (pos m + 1)).toNat + 1 ≤ 2 * L + 2 := by omega
  have hmL : m + 1 ≤ L := by omega
  have hmul := Nat.mul_le_mul_right (12 * (L + 1)^2) hmL
  refine ⟨_, ?_, ((run.append move).append read).append clean⟩
  nlinarith [Nat.zero_le (L * L * L)]

theorem RegisterChain.store {data : ℤ → Atom} {pos : ℕ → ℤ} {R : ℕ}
    (bank : RegisterChain data pos R) (current : Option ℤ) {a : ℤ} {m L : ℕ}
    (source : UnaryField data a m) (hm : m < R) (hR : R ≤ L)
    (hsep : ∀ r < R, pos r + r + 1 < a) (hL : a + m + 2 ≤ L)
    (bit : Bool) :
    ∃ n, n ≤ 16 * (L + 1)^3 ∧
      MachineRun norTable
        (norConfig data current (some a) none (pos 0) (.nextCandidate (.store bit))) n
        (norConfig (Function.update data (pos m + m + 1) (.bit bit)) current none none
          (a - 1) .clearInstruction) := by
  obtain ⟨n, hn, run⟩ := bank.search current (.store bit) source hm hsep hL
  have move := matching_read_head data current a (pos m) m (.store bit)
  have write := write_register data current a (pos m) m bit
  have clean := cleanup_access (Function.update data (pos m + m + 1) (.bit bit)) current
    a (pos m) m (hsep m hm) .advance
  have hb0 := bank.nonnegative m hm
  have hsep0 := hsep m hm
  have hd : ((a - (pos m + 1)).toNat : ℤ) = a - (pos m + 1) :=
    Int.toNat_of_nonneg (by omega)
  have hc : m + 1 + (a - (pos m + 1)).toNat + 1 ≤ 2 * L + 2 := by omega
  have hmL : m + 1 ≤ L := by omega
  have hmul := Nat.mul_le_mul_right (12 * (L + 1)^2) hmL
  have finished := ((run.append move).append write).append clean
  simp only [afterSource, direction, Bool.false_eq_true, ↓reduceIte, ← sub_eq_add_neg] at finished
  refine ⟨_, ?_, finished⟩
  nlinarith [Nat.zero_le (L * L * L)]

theorem to_bank (data : ℤ → Atom) (current : Option ℤ) (a : ℤ) (access : Access)
    (ha : 4 ≤ a) (hbank : ∀ z, data z = .bank ↔ z = 3) :
    MachineRun norTable (norConfig data current (some a) none (a - 1) (.toBank access))
      ((a - 4).toNat + 1)
      (norConfig data current (some a) none 4 (.nextCandidate access)) := by
  have seek := seek_left_to norTable (paperCells data current (some a) none)
    (fun c ↦ decide (c.atom = .bank)) (.toBank access) (.nextCandidate access) (a - 1) 3
    (by omega) (by
      intro z
      change decide (data z = .bank) = true ↔ z = 3
      rw [decide_eq_true_eq]
      exact hbank z) (by intro c; simp [norTable])
  have he : a - 1 - 3 = a - 4 := by omega
  simpa only [he, Int.reduceAdd] using seek

end MindFormal.A595Paper
