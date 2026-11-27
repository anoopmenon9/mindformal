import MindFormal.Tools.A595Paper.RegisterSearch

set_option linter.style.header false

namespace MindFormal.A595Paper

theorem matching_read_head (data : ℤ → Atom) (current : Option ℤ) (a b : ℤ) (nb : ℕ)
    (access : Access) :
    MachineRun norTable
      (norConfig data current (some a) (some b) (b + nb + 2) (.compare access (.finish true))) 1
      (norConfig data current (some a) (some b) (b + nb + 1) (.readWrite access)) := by
  have hs := MachineRun.single (δ := norTable) (q := .readWrite access)
    (s := paperCells data current (some a) (some b) (b + nb + 2)) (right := false)
    (c := norConfig data current (some a) (some b) (b + nb + 2)
      (.compare access (.finish true))) rfl
  simpa [norConfig, step_same_data, direction, add_assoc] using hs

theorem read_operand {data : ℤ → Atom} (current : Option ℤ) (a b : ℤ) (nb : ℕ)
    (access : Access) (hread : ∀ bit, access ≠ .store bit) (bit : Bool)
    (hbit : data (b + nb + 1) = .bit bit) :
    MachineRun norTable
      (norConfig data current (some a) (some b) (b + nb + 1) (.readWrite access)) 1
      (norConfig data current (some a) (some b) (b + nb)
        (.unmarkCandidate (accessReturn access bit))) := by
  have hδ : norTable (.readWrite access) (paperCells data current (some a) (some b)
      (b + nb + 1)) = some (.unmarkCandidate (accessReturn access bit),
        paperCells data current (some a) (some b) (b + nb + 1), false) := by
    cases access <;> simp_all [norTable]
  have hs := MachineRun.single
    (c := norConfig data current (some a) (some b) (b + nb + 1) (.readWrite access)) hδ
  simpa [norConfig, step_same_data, direction] using hs

theorem write_register (data : ℤ → Atom) (current : Option ℤ) (a b : ℤ) (nb : ℕ)
    (bit : Bool) :
    MachineRun norTable
      (norConfig data current (some a) (some b) (b + nb + 1) (.readWrite (.store bit))) 1
      (norConfig (Function.update data (b + nb + 1) (.bit bit)) current (some a) (some b)
        (b + nb) (.unmarkCandidate .advance)) := by
  have hs := MachineRun.single (δ := norTable) (q := .unmarkCandidate .advance)
    (s := {(paperCells data current (some a) (some b) (b + nb + 1)) with atom := .bit bit})
    (right := false)
    (c := norConfig data current (some a) (some b) (b + nb + 1) (.readWrite (.store bit))) rfl
  simp only [norConfig, Configuration.step] at hs
  rw [paperCells_write_data] at hs
  simpa only [norConfig, direction, Bool.false_eq_true, ↓reduceIte,
    add_neg_cancel_right] using hs

theorem unmark_candidate (data : ℤ → Atom) (current : Option ℤ) (a b h : ℤ)
    (hh : b ≤ h) (action : ReturnAction) :
    MachineRun norTable
      (norConfig data current (some a) (some b) h (.unmarkCandidate action))
      ((h - b).toNat + 1)
      (norConfig data current (some a) none (b + 1) (.returnSource action)) := by
  have back := scan_to_left norTable (paperCells data current (some a) (some b)) Cell.candidate
    (.unmarkCandidate action) h b hh
    (fun z ↦ paperCells_candidate _ _ _ _ _) (by intro c hc; simp [norTable, hc])
  have clear : MachineRun norTable
      (norConfig data current (some a) (some b) b (.unmarkCandidate action)) 1
      (norConfig data current (some a) none (b + 1) (.returnSource action)) := by
    have hs := MachineRun.single (δ := norTable) (q := .returnSource action)
      (s := {(paperCells data current (some a) (some b) b) with candidate := false}) (right := true)
      (c := norConfig data current (some a) (some b) b (.unmarkCandidate action))
      (by simp [norTable])
    simp only [norConfig, Configuration.step] at hs
    rw [paperCells_clear_candidate] at hs
    exact hs
  exact back.append clear

theorem return_source (data : ℤ → Atom) (current : Option ℤ) (a h : ℤ)
    (hh : h ≤ a) (action : ReturnAction) :
    MachineRun norTable (norConfig data current (some a) none h (.returnSource action))
      ((a - h).toNat + 1)
      (norConfig data current none none (a + direction (afterSource action).2)
        (afterSource action).1) := by
  have seek := scan_to_right norTable (paperCells data current (some a) none) Cell.source
    (.returnSource action) h a hh
    (fun z ↦ paperCells_source _ _ _ _ _) (by intro c hc; simp [norTable, hc])
  have clear : MachineRun norTable
      (norConfig data current (some a) none a (.returnSource action)) 1
      (norConfig data current none none (a + direction (afterSource action).2)
        (afterSource action).1) := by
    have hs := MachineRun.single (δ := norTable) (q := (afterSource action).1)
      (s := {(paperCells data current (some a) none a) with source := false})
      (right := (afterSource action).2)
      (c := norConfig data current (some a) none a (.returnSource action))
      (by simp [norTable])
    simp only [norConfig, Configuration.step] at hs
    rw [paperCells_clear_source] at hs
    exact hs
  exact seek.append clear

theorem cleanup_access (data : ℤ → Atom) (current : Option ℤ) (a b : ℤ) (nb : ℕ)
    (hsep : b + nb + 1 < a) (action : ReturnAction) :
    MachineRun norTable
      (norConfig data current (some a) (some b) (b + nb) (.unmarkCandidate action))
      (nb + 1 + (a - (b + 1)).toNat + 1)
      (norConfig data current none none (a + direction (afterSource action).2)
        (afterSource action).1) := by
  have clear := unmark_candidate data current a b (b + nb) (by omega) action
  have seek := return_source data current a (b + 1) (by omega) action
  have hd : (b + (nb : ℤ) - b).toNat = nb := by omega
  simpa only [hd, Nat.add_assoc] using clear.append seek

end MindFormal.A595Paper
