import MindFormal.Tools.A595Paper.NorInstruction

set_option linter.style.header false

namespace MindFormal.A595Paper

theorem clear_instruction (data : ℤ → Atom) (i h : ℤ) (hh : i ≤ h) :
    MachineRun norTable (norConfig data (some i) none none h .clearInstruction)
      ((h - i).toNat + 1) (norConfig data none none none (i + 1) .advance) := by
  have back := scan_to_left norTable (paperCells data (some i) none none) Cell.current
    .clearInstruction h i hh (by intro z; simp [paperCells, markedAt, eq_comm])
    (by intro c hc; simp [norTable, hc])
  have clear : MachineRun norTable (norConfig data (some i) none none i .clearInstruction) 1
      (norConfig data none none none (i + 1) .advance) := by
    have hs := MachineRun.single (δ := norTable) (q := .advance)
      (s := {(paperCells data (some i) none none i) with current := false}) (right := true)
      (c := norConfig data (some i) none none i .clearInstruction)
      (by simp [norTable, paperCells, markedAt])
    simp only [norConfig, Configuration.step] at hs
    rw [paperCells_clear_current] at hs
    exact hs
  exact back.append clear

theorem advance_instruction (data : ℤ → Atom) (h next : ℤ) (hh : h ≤ next)
    (hi : data next = .instruction)
    (hgap : ∀ z, h ≤ z → z < next → data z ≠ .instruction ∧ data z ≠ .finish) :
    MachineRun norTable (norConfig data none none none h .advance)
      ((next - h).toNat + 1)
      (norConfig data (some next) none none (next + 1) .activateFirst) := by
  have hd : ((next - h).toNat : ℤ) = next - h := Int.toNat_of_nonneg (by omega)
  have run := scan_right norTable (paperCells data none none none) h .advance
    (next - h).toNat (by
      intro k hk
      obtain ⟨hg, hf⟩ := hgap (h + k) (by omega) (by omega)
      simp only [norTable, paperCells_atom, hg, hf, ↓reduceIte])
  have he : h + ((next - h).toNat : ℤ) = next := by omega
  rw [he] at run
  have mark : MachineRun norTable (norConfig data none none none next .advance) 1
      (norConfig data (some next) none none (next + 1) .activateFirst) := by
    have hs := MachineRun.single (δ := norTable) (q := .activateFirst)
      (s := {(paperCells data none none none next) with current := true}) (right := true)
      (c := norConfig data none none none next .advance)
      (by simp only [norTable, paperCells_atom, hi, ↓reduceIte])
    simp only [norConfig, Configuration.step] at hs
    rw [paperCells_set_current] at hs
    exact hs
  exact run.append mark

theorem find_first_instruction (data : ℤ → Atom) (first : ℤ) (hh : 3 ≤ first)
    (hi : data first = .instruction)
    (hgap : ∀ z, 3 ≤ z → z < first → data z ≠ .instruction) :
    MachineRun norTable (norConfig data none none none 3 .findInstruction)
      ((first - 3).toNat + 1)
      (norConfig data (some first) none none (first + 1) .activateFirst) := by
  have hd : ((first - 3).toNat : ℤ) = first - 3 := Int.toNat_of_nonneg (by omega)
  have run := scan_right norTable (paperCells data none none none) 3 .findInstruction
    (first - 3).toNat (by
      intro k hk
      have hg := hgap (3 + k) (by omega) (by omega)
      simp only [norTable, paperCells_atom, hg, ↓reduceIte])
  have he : 3 + ((first - 3).toNat : ℤ) = first := by omega
  rw [he] at run
  have mark : MachineRun norTable (norConfig data none none none first .findInstruction) 1
      (norConfig data (some first) none none (first + 1) .activateFirst) := by
    have hs := MachineRun.single (δ := norTable) (q := .activateFirst)
      (s := {(paperCells data none none none first) with current := true}) (right := true)
      (c := norConfig data none none none first .findInstruction)
      (by simp only [norTable, paperCells_atom, hi, ↓reduceIte])
    simp only [norConfig, Configuration.step] at hs
    rw [paperCells_set_current] at hs
    exact hs
  exact run.append mark

theorem advance_to_end (data : ℤ → Atom) (h ending : ℤ) (hh : h ≤ ending)
    (hi : data ending = .finish)
    (hgap : ∀ z, h ≤ z → z < ending → data z ≠ .instruction ∧ data z ≠ .finish) :
    MachineRun norTable (norConfig data none none none h .advance)
      ((ending - h).toNat + 1)
      (norConfig data none none none (ending - 1) .lastField) := by
  have hd : ((ending - h).toNat : ℤ) = ending - h := Int.toNat_of_nonneg (by omega)
  have run := scan_right norTable (paperCells data none none none) h .advance
    (ending - h).toNat (by
      intro k hk
      obtain ⟨hg, hf⟩ := hgap (h + k) (by omega) (by omega)
      simp only [norTable, paperCells_atom, hg, hf, ↓reduceIte])
  have he : h + ((ending - h).toNat : ℤ) = ending := by omega
  rw [he] at run
  have move : MachineRun norTable (norConfig data none none none ending .advance) 1
      (norConfig data none none none (ending - 1) .lastField) := by
    have hs := MachineRun.single (δ := norTable) (q := .lastField)
      (s := paperCells data none none none ending) (right := false)
      (c := norConfig data none none none ending .advance) (by simp [norTable, hi])
    simpa [norConfig, step_same_data, direction, sub_eq_add_neg] using hs
  exact run.append move

theorem locate_last_field (data : ℤ → Atom) (h a : ℤ) (hh : a ≤ h)
    (ha : data a = .field) (hgap : ∀ z, a < z → z ≤ h → data z ≠ .field) :
    MachineRun norTable (norConfig data none none none h .lastField)
      ((h - a).toNat + 1)
      (norConfig data none (some a) none (a - 1) (.toBank .answer)) := by
  have hd : ((h - a).toNat : ℤ) = h - a := Int.toNat_of_nonneg (by omega)
  have run := scan_left norTable (paperCells data none none none) h .lastField
    (h - a).toNat (by
      intro k hk
      have hg := hgap (h - k) (by omega) (by omega)
      simp only [norTable, paperCells_atom, hg, ↓reduceIte])
  have he : h - ((h - a).toNat : ℤ) = a := by omega
  rw [he] at run
  have mark : MachineRun norTable (norConfig data none none none a .lastField) 1
      (norConfig data none (some a) none (a - 1) (.toBank .answer)) := by
    have hs := MachineRun.single (δ := norTable) (q := .toBank .answer)
      (s := {(paperCells data none none none a) with source := true}) (right := false)
      (c := norConfig data none none none a .lastField)
      (by simp only [norTable, paperCells_atom, ha, ↓reduceIte])
    simp only [norConfig, Configuration.step] at hs
    rw [paperCells_set_source] at hs
    exact hs
  exact run.append mark

end MindFormal.A595Paper
