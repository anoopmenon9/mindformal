import MindFormal.Tools.A595Paper.RegisterAccess

set_option linter.style.header false

namespace MindFormal.A595Paper

theorem activate_first (data : ℤ → Atom) (current : Option ℤ) (a : ℤ)
    (ha : data a = .field) :
    MachineRun norTable (norConfig data current none none a .activateFirst) 1
      (norConfig data current (some a) none (a - 1) (.toBank .first)) := by
  have hs := MachineRun.single (δ := norTable) (q := .toBank .first)
    (s := {(paperCells data current none none a) with source := true}) (right := false)
    (c := norConfig data current none none a .activateFirst)
    (by simp only [norTable, paperCells_atom, ha, ↓reduceIte])
  simp only [norConfig, Configuration.step] at hs
  rw [paperCells_set_source] at hs
  exact hs

theorem next_field (data : ℤ → Atom) (current : Option ℤ) (h a : ℤ) (access : Access)
    (ha : data a = .field) (hh : h ≤ a)
    (hgap : ∀ z, h ≤ z → z < a → data z ≠ .field) :
    MachineRun norTable (norConfig data current none none h (.nextField access))
      ((a - h).toNat + 1)
      (norConfig data current (some a) none (a - 1) (.toBank access)) := by
  have hd : ((a - h).toNat : ℤ) = a - h := Int.toNat_of_nonneg (by omega)
  have run := scan_right norTable (paperCells data current none none) h (.nextField access)
    (a - h).toNat (by
      intro k hk
      have hc := hgap (h + k) (by omega) (by omega)
      simp only [norTable, paperCells_atom, hc, ↓reduceIte])
  have he : h + ((a - h).toNat : ℤ) = a := by omega
  rw [he] at run
  have mark : MachineRun norTable (norConfig data current none none a (.nextField access)) 1
      (norConfig data current (some a) none (a - 1) (.toBank access)) := by
    have hs := MachineRun.single (δ := norTable) (q := .toBank access)
      (s := {(paperCells data current none none a) with source := true}) (right := false)
      (c := norConfig data current none none a (.nextField access))
      (by simp only [norTable, paperCells_atom, ha, ↓reduceIte])
    simp only [norConfig, Configuration.step] at hs
    rw [paperCells_set_source] at hs
    exact hs
  exact run.append mark

theorem RegisterChain.fetch_from_field {data : ℤ → Atom} {pos : ℕ → ℤ} {R : ℕ}
    (bank : RegisterChain data pos R) (current : Option ℤ) {a : ℤ} {m L : ℕ}
    (access : Access) (hread : ∀ bit, access ≠ .store bit)
    (source : UnaryField data a m) (hm : m < R) (hR : R ≤ L) (hpos : pos 0 = 4)
    (hbank : ∀ z, data z = .bank ↔ z = 3)
    (hsep : ∀ r < R, pos r + r + 1 < a) (hL : a + m + 2 ≤ L)
    (bit : Bool) (hbit : data (pos m + m + 1) = .bit bit) :
    ∃ n, n ≤ 17 * (L + 1)^3 ∧
      MachineRun norTable
        (norConfig data current (some a) none (a - 1) (.toBank access)) n
        (norConfig data current none none
          (a + direction (afterSource (accessReturn access bit)).2)
          (afterSource (accessReturn access bit)).1) := by
  have hsep0 := hsep 0 (by omega)
  rw [hpos] at hsep0
  have entry := to_bank data current a access (by omega) hbank
  obtain ⟨n, hn, run⟩ := bank.fetch current access hread source hm hR hsep hL bit hbit
  rw [hpos] at run
  have hd : ((a - 4).toNat : ℤ) = a - 4 := Int.toNat_of_nonneg (by omega)
  have he : (a - 4).toNat + 1 ≤ L + 1 := by omega
  refine ⟨_, ?_, entry.append run⟩
  nlinarith [Nat.zero_le (L * L * L)]

theorem RegisterChain.store_from_field {data : ℤ → Atom} {pos : ℕ → ℤ} {R : ℕ}
    (bank : RegisterChain data pos R) (current : Option ℤ) {a : ℤ} {m L : ℕ}
    (source : UnaryField data a m) (hm : m < R) (hR : R ≤ L) (hpos : pos 0 = 4)
    (hbank : ∀ z, data z = .bank ↔ z = 3)
    (hsep : ∀ r < R, pos r + r + 1 < a) (hL : a + m + 2 ≤ L)
    (bit : Bool) :
    ∃ n, n ≤ 17 * (L + 1)^3 ∧
      MachineRun norTable
        (norConfig data current (some a) none (a - 1) (.toBank (.store bit))) n
        (norConfig (Function.update data (pos m + m + 1) (.bit bit)) current none none
          (a - 1) .clearInstruction) := by
  have hsep0 := hsep 0 (by omega)
  rw [hpos] at hsep0
  have entry := to_bank data current a (.store bit) (by omega) hbank
  obtain ⟨n, hn, run⟩ := bank.store current source hm hR hsep hL bit
  rw [hpos] at run
  have hd : ((a - 4).toNat : ℤ) = a - 4 := Int.toNat_of_nonneg (by omega)
  have he : (a - 4).toNat + 1 ≤ L + 1 := by omega
  refine ⟨_, ?_, entry.append run⟩
  nlinarith [Nat.zero_le (L * L * L)]

end MindFormal.A595Paper
